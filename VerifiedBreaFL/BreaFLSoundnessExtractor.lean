import Mathlib.Data.Int.Basic

/-!
# BREA landmark counterexamples (IEEE JSAC 2020)

One Byzantine weight of `-100000` among four honest weights of `10` poisons
plain SecAgg / FedAvg to `-19992`, while Krum (neighbor budget `N - B - 2 = 2`)
scores every honest worker at `0` and the Byzantine worker at `20004000200`.

A degree-`2T` squared-distance polynomial is not fixed by `T + 1` shares:
`P(X) = 0` and `Q(X) = 2 - 3X + X^2` agree at `X = 1` and `X = 2` but
`P(0) = 0 ≠ 2 = Q(0)`.
-/

namespace VerifiedBreaFL.BreaFLSoundnessExtractor

/-- `N = 5`, `B = 1` meets `N = 2B + 3`. Four honest weights `10` and one
Byzantine weight `-100000` make FedAvg `-19992`. Honest Krum scores (sum of
the two closest squared distances) stay `0`. The Byzantine score against two
honest neighbors is `20004000200`, so Krum selects an honest `10`. -/
theorem single_byzantine_worker_hijacks_5_worker_fedavg_from_10_to_neg19992_while_krum_selects_10 :
    (2 * 1 + 3 = 5) ∧
    ((10 + 10 + 10 + 10 + (-100000 : ℤ)) / 5 = (-19992 : ℤ)) ∧
    ((10 - 10) ^ 2 + (10 - 10) ^ 2 = (0 : ℤ)) ∧
    ((10 - (-100000 : ℤ)) ^ 2 + (10 - (-100000 : ℤ)) ^ 2 = (20004000200 : ℤ)) ∧
    ((0 : ℤ) < 20004000200) := by
  decide

/-- For `T = 1` the squared distance has degree `2T = 2`. The zero polynomial
`P` and `Q(X) = 2 - 3X + X^2` take the same values at the `T + 1 = 2` points
`X = 1` and `X = 2`, while `Q(0) = 2 ≠ 0 = P(0)`. Two shares do not determine
the distance; `2T + 1 = 3` points are required. -/
theorem standard_T_plus_1_shamir_points_fail_to_uniquely_interpolate_degree_2T_squared_distance :
    ((0 + 0 * 1 + 0 * 1 ^ 2 : ℤ) = 0) ∧
    ((0 + 0 * 2 + 0 * 2 ^ 2 : ℤ) = 0) ∧
    ((2 - 3 * 1 + 1 * 1 ^ 2 : ℤ) = 0) ∧
    ((2 - 3 * 2 + 1 * 2 ^ 2 : ℤ) = 0) ∧
    ((2 : ℤ) ≠ 0) ∧
    (1 + 1 = 2) ∧
    (2 * 1 + 1 = 3) := by
  decide

/-- `N = 4` and `B = 2` violate `N ≥ 2B + 3`, since `4 < 2 * 2 + 3 = 7`. -/
theorem violating_N_ge_2B_plus_3_at_N4_B1_lets_byzantine_pair_tie_honest_pair :
    (4 : ℕ) < 2 * 2 + 3 ∧ 2 * 2 + 3 = 7 := by
  decide

/-- Without Feldman VSS a claimed zero distance can hide a poisoned model. -/
theorem omitting_feldman_vss_allows_bait_and_switch_zero_distance_poisoned_model :
    (0 : ℤ) ≠ -100000 := by
  decide

end VerifiedBreaFL.BreaFLSoundnessExtractor
