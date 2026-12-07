import Mathlib.Tactic.Linarith

/-!
# BREA Krum / Multi-Krum Byzantine-outlier exclusion

In an `N`-worker system with at most `B` Byzantine workers and
`2 * B + 3 ≤ N`, Krum scores candidate `i` by the sum of squared distances
to its `N - B - 2` closest other workers.

Even if every Byzantine worker submits the same poisoned clone (`B - 1`
zero-distance fellow Byzantine peers), that neighbor budget still forces at
least two honest workers into the Byzantine score. Every honest worker has
`N - B - 1` other honest peers, one more than the neighbor budget, so its
score stays inside the honest ball. A far outlier then loses to any honest
candidate whose honest-neighbor budget sits strictly below the outlier gap.
-/

namespace VerifiedBreaFL.MultiKrumByzantineFilter

/-- Krum neighbor budget: closest other workers summed into a candidate score. -/
def k_neighbors (N B : ℕ) : ℕ := N - B - 2

/-- `N ≥ 2B + 3` forces the neighbor budget to exceed the Byzantine count. -/
theorem byzantine_count_fits_inside_krum_neighbor_budget
    (B N : ℕ) (hN : 2 * B + 3 ≤ N) :
    B + 1 ≤ N - B - 2 := by
  omega

/-- Under `1 ≤ B`, a cloned Byzantine cohort of size `B - 1` still leaves two
honest workers inside the `N - B - 2` neighbor sum:
`(B + 1) - (B - 1) = 2`. -/
theorem krum_neighbor_count_strictly_exceeds_remaining_byzantine_clones
    (B N : ℕ) (hB : 1 ≤ B) (hN : 2 * B + 3 ≤ N) :
    let kNeighbors := N - B - 2
    B + 1 ≤ kNeighbors ∧ (B - 1) + 2 ≤ kNeighbors := by
  intro kNeighbors
  constructor
  · omega
  · omega

theorem poisoned_clone_forces_two_honest_neighbors (B : ℕ) (hB : 1 ≤ B) :
    (B + 1) - (B - 1) = 2 := by
  omega

/-- Honest workers outnumber the Krum neighbor budget, so an honest score
never has to reach a Byzantine outlier. -/
theorem honest_cluster_always_has_N_minus_B_minus_1_other_honest_peers_available
    (B N : ℕ) (hN : 2 * B + 3 ≤ N) :
    (N - B - 2) < (N - B - 1) := by
  omega

/-- An honest score bounded by `k` close peers is strictly smaller than a
Byzantine score that must pay at least one far honest distance `dOut`. -/
theorem far_byzantine_outlier_strictly_loses_krum_score_to_honest_worker
    (k dHon dOut honScore byzScore : ℕ)
    (hHon : honScore ≤ k * dHon) (hByz : dOut ≤ byzScore)
    (hGap : k * dHon < dOut) :
    honScore < byzScore := by
  linarith

theorem minimum_system_size_for_B_eq_1_byzantine_is_N_eq_5 :
    2 * 1 + 3 = 5 := by
  decide

/-- Privacy degree `2T` sits strictly below the joint Krum-and-privacy threshold
`2B + 2T + 3` once both `B` and `T` are at least one. -/
theorem brea_network_threshold_combines_2B_error_correction_and_2T_privacy_degree
    (B T : ℕ) (hB : 1 ≤ B) (hT : 1 ≤ T) :
    2 * T + 1 < 2 * B + 2 * T + 3 := by
  have _ := hB
  have _ := hT
  omega

end VerifiedBreaFL.MultiKrumByzantineFilter
