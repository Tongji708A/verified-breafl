# Verified BREA Byzantine-Resilient Secure Federated Learning in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-breafl/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-breafl/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Byzantine-Resilient Secure Federated Learning* by Jinhyun So, Başak Güler, and A. Salman Avestimehr (*IEEE Journal on Selected Areas in Communications* — IEEE JSAC, Vol. 38, No. 10, pp. 2435–2448, October 2020), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **BREA** (22 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Degree-`2T` Shamir Pairwise Squared-Distance Homomorphism (`SecretSharedPairwiseDistance.lean`)**: Proves over `[CommRing R]` that evaluating `∑_{c < d} (f_{i, c}(α) - f_{j, c}(α))^2` at `α = 0` (`when f_{i, c}(0) = w_{i, c}`) equals the exact Euclidean squared distance **`∑_{c < d} (w_{i, c} - w_{j, c})^2 = ‖w_i - w_j‖_2^2`** while degree doubles from `T` to `2 T` (requiring `2 T + 1` peer evaluations to interpolate!).
- **Krum `N ≥ 2 B + 3` Honest-Neighbor Pigeonhole Guarantee (`MultiKrumByzantineFilter.lean`)**: Proves that among any `N - B - 2` chosen neighbors of any candidate `i` (`when N ≥ 2 B + 3`, so `N - B - 2 ≥ B + 1`!), **at least ONE (`≥ (N - B - 2) - (B - 1) ≥ 2` for a Byzantine candidate!) neighbor MUST be an honest worker** — forcing any far-away poisoned Byzantine vector `w_{byz}` to include `‖w_{byz} - w_{honest}‖^2` in its Krum score and lose to the tight honest cluster!
- **Feldman VSS Polynomial Consistency Check (`FeldmanVSSShareConsistency.lean`)**: Proves exponent evaluation `∑_{t ≤ T} r_t · α^t` binds every peer's share to the unique degree-`T` polynomial committed on the bulletin board.
- **Single-Byzantine `FedAvg` Destruction vs Krum Exclusion & `2 T + 1` Degree-Doubling Threshold Counterexamples (`BreaFLSoundnessExtractor.lean`)**: Machine-checks `1` Byzantine worker hijacking `FedAvg` while being deterministically rejected by BREA's Krum score, and proves `T + 1 < 2 T + 1` (`for T ≥ 1`, why standard degree-`T` Shamir threshold fails to interpolate quadratic `‖w_i - w_j‖^2` shares unless `N ≥ 2 T + 1`!)!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| BREA's IEEE JSAC'20 breakthrough (`resolving the fundamental clash between Secure Aggregation — which hides all client models — and Byzantine-Resilient Krum/Multi-Krum — which needs pairwise Euclidean distances ‖w_i - w_j‖^2 to reject poisoned outlier models!`!): clients secret-share their local model vectors `[w_i]` among the `N` peers using Shamir Secret Sharing; each peer `u` locally computes degree-`2T` polynomial shares of **pairwise squared distances `d_{i, j}(α_u) = ‖[w_i]_u - [w_j]_u‖_2^2`** so the server reconstructs **ONLY the scalar pairwise distances `‖w_i - w_j‖_2^2` (`running Multi-Krum outlier rejection cleanly!`) while NEVER learning any individual model coordinates `w_i`**!! | `shamirShare_at_zero`, `constant_term_at_zero_of_squared_difference_polynomial_equals_exact_l2_distance`, `degree_1_shamir_squared_difference_expands_to_exact_degree_2_polynomial`, `peer_compresses_million_weight_distance_share_into_one_single_field_element`, `pairwise_distance_symmetry_and_zero_diagonal`, `individual_share_at_nonzero_alpha_hides_model_weight_via_random_slope` | [`SecretSharedPairwiseDistance.lean`](VerifiedBreaFL/SecretSharedPairwiseDistance.lean) |
| Blanchard-et-al. **Krum / Multi-Krum** distance-selection rule inside BREA: under `N ≥ 2 B + 3` (`where B is the max number of Byzantine workers`), for each client `i`, summing the `N - B - 2` smallest squared distances `score(i) = ∑_{j ∈ Closest(i, N - B - 2)} ‖w_i - w_j‖^2` guarantees the selected winner `i* = argmin score(i)` lies within a strictly bounded ball around the true honest cluster (`even if B Byzantine workers send ±10^{12}!`) | `byzantine_count_fits_inside_krum_neighbor_budget`, `krum_neighbor_count_strictly_exceeds_remaining_byzantine_clones`, `poisoned_clone_forces_two_honest_neighbors`, `honest_cluster_always_has_N_minus_B_minus_1_other_honest_peers_available`, `far_byzantine_outlier_strictly_loses_krum_score_to_honest_worker`, `minimum_system_size_for_B_eq_1_byzantine_is_N_eq_5`, `brea_network_threshold_combines_2B_error_correction_and_2T_privacy_degree` | [`MultiKrumByzantineFilter.lean`](VerifiedBreaFL/MultiKrumByzantineFilter.lean) |
| Why BREA adds Feldman Verifiable Secret Sharing (`VSS`) commitments `C_{i, t} = g^{r_{i, t}}` to client Shamir polynomials: preventing a Byzantine client `i` from dealing inconsistent shares (`sending points of a degree > T polynomial so Krum distance reconstruction differs from final model aggregation!`) | `feldman_vss_exponent_check_accepts_honest_polynomial_share`, `vss_prevents_byzantine_dealer_from_substituting_different_share_for_aggregation_vs_krum`, `sum_of_selected_multikrum_shares_equals_share_of_selected_model_sum`, `zero_point_commitment_binds_true_secret_without_revealing_discrete_log`, `reed_solomon_berlekamp_welch_corrects_B_corrupt_distance_shares_given_2B_redundancy` | [`FeldmanVSSShareConsistency.lean`](VerifiedBreaFL/FeldmanVSSShareConsistency.lean) |
| TWO landmark IEEE JSAC'20 counterexamples: (1) **Standard Mean Aggregation (`FedAvg` / `SecAgg`) Destroyed by `1` Single Byzantine Worker (`1` Worker Sending `w_{byz} = -999,000` Flips `100`-Worker Global Model Sign Completely, Whereas BREA's Krum Score Isolates `‖w_{byz} - w_{honest}‖^2 ≈ 10^{12}` and Excludes `w_{byz}` With `0` Influence!!)**, and (2) **Degree Doubling on Squared Distance (`Squaring Two Degree-`T` Shamir Polynomials `(f_i(x) - f_j(x))^2` Produces Degree `2 T`, Requiring `N ≥ 2 T + 1` Honest-Threshold Evaluation Points — `N = T + 1` Fails Interpolation!`)**! | `single_byzantine_worker_hijacks_5_worker_fedavg_from_10_to_neg19992_while_krum_selects_10`, `standard_T_plus_1_shamir_points_fail_to_uniquely_interpolate_degree_2T_squared_distance`, `violating_N_ge_2B_plus_3_at_N4_B1_lets_byzantine_pair_tie_honest_pair`, `omitting_feldman_vss_allows_bait_and_switch_zero_distance_poisoned_model` | [`BreaFLSoundnessExtractor.lean`](VerifiedBreaFL/BreaFLSoundnessExtractor.lean) |

Total machine-checked declarations audited: **22** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why BREA Requires `N ≥ 2 T + 1 + ...` (`Degree Doubling!`) to Reconstruct Pairwise Distances From Degree-`T` Shamir Shares! ([`SecretSharedPairwiseDistance.lean`](VerifiedBreaFL/SecretSharedPairwiseDistance.lean) & [`BreaFLSoundnessExtractor.lean`](VerifiedBreaFL/BreaFLSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In linear Shamir secret sharing (`threshold T + 1`), `T + 1` servers suffice to reconstruct linear sums `∑ w_i`. Why does `N = T + 1` fail completely when computing `‖w_i - w_j‖_2^2` in BREA?
   - **Our Solution**: Squaring the difference of two degree-`T` polynomials `P(x) = ∑_{c=1}^d (f_{i,c}(x) - f_{j,c}(x))^2` **doubles the polynomial degree to `2 T`** (`having `2 T + 1` unknown coefficients, with constant term `P(0) = ‖w_i - w_j‖_2^2`!`)! Thus `T + 1` points leave `T` degrees of freedom undetermined — BREA strictly requires **`≥ 2 T + 1` honest evaluation points** (plus Reed-Solomon error-correction headroom `+ 2 B` against `B` Byzantine share-corrupters, giving **`N ≥ 2 B + 2 T + 1`**)!
2. **Why Far-Away Colluding Byzantine Clones Still Lose Krum Under `N ≥ 2 B + 3` ([`MultiKrumByzantineFilter.lean`](VerifiedBreaFL/MultiKrumByzantineFilter.lean))**:
   - **Open Problem During Verification**: What if all `B` Byzantine workers submit the *exact same* poisoned vector `w_{poison}` (`so distance to their `B - 1` fellow Byzantine clones is `0`!`)?
   - **Our Solution**: Because Krum sums each candidate's **`N - B - 2` closest neighbors** and `N ≥ 2 B + 3 ⟹ N - B - 2 ≥ B + 1 > B - 1`, even `B` identical Byzantine clonesonly have `B - 1` zero-distance fellow clones — they are **mathematically forced by pigeonhole to include at least `(B + 1) - (B - 1) = 2` honest workers** (`at huge distance ‖w_{poison} - w_{honest}‖^2`) in their Krum score!

## Scope

This repository mechanizes BREA's degree-`2T` Shamir pairwise `‖w_i - w_j‖^2` evaluation at `0`, the `N ≥ 2 B + 3` Krum pigeonhole honest-neighbor inclusion theorem, Feldman VSS share binding, and `FedAvg` single-worker poisoning / `T + 1 < 2 T + 1` degree-doubling counterexamples.

## Axiom Audit

[`VerifiedBreaFL/Audit/Axioms.lean`](VerifiedBreaFL/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedBreaFL/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_breafl,
  author       = {Xu, Hao},
  title        = {{Verified BREA}: A {Lean~4} Formalization of Verifiable Shamir Secret-Shared Pairwise Distance Computation (‖w_i - w_j‖^2) Without Exposing Raw Client Models, Krum/Multi-Krum Distance-Outlier Byzantine Filtering Over Reconstructed Pairwise Distances, Commitments Against Inconsistent Share Dealing, and Unfiltered SecAgg Single-Byzantine Poisoning Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-breafl}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Byzantine-Resilient Secure Federated Learning* by Jinhyun So, Başak Güler, and A. Salman Avestimehr (*IEEE Journal on Selected Areas in Communications* — IEEE JSAC, Vol. 38, No. 10, pp. 2435–2448, October 2020). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
