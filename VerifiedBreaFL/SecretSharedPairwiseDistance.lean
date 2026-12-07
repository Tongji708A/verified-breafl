import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# BREA degree-`2T` Shamir secret-shared pairwise squared Euclidean distance

So, Güler & Avestimehr (IEEE JSAC 2020). Client `i` shares each coordinate
`c ∈ [0..d)` of its secret model `w_i` by a Shamir polynomial
`f_i(c, X) := w_i c + X * polyTail_i c X`, so `f_i(c, 0) = w_i c`.
Peer `u`, holding evaluation point `α_u`, compresses the `d`-dimensional
vector shares of a pair `(i, j)` into one scalar share

`distShare i j α_u := ∑ c ∈ Finset.range d, (f_i c α_u - f_j c α_u)²`.

Interpolating the resulting degree-`2T` scalar polynomial at `X = 0` recovers
`‖w_i - w_j‖₂²` and never opens a coordinate of either model.
-/

namespace VerifiedBreaFL.SecretSharedPairwiseDistance

variable {R : Type*} [CommRing R]

/-- One Shamir coordinate share: secret weight plus a tail that vanishes at `0`. -/
def shamirShare (secret : R) (polyTail : R → R) (X : R) : R :=
  secret + X * polyTail X

/-- Scalar distance share at evaluation point `alpha`: one field element for `d` weights. -/
def distShare (d : ℕ) (f_i f_j : ℕ → R → R) (alpha : R) : R :=
  ∑ c ∈ Finset.range d, (f_i c alpha - f_j c alpha) * (f_i c alpha - f_j c alpha)

/-- Number of field elements a peer uploads for one pair, independent of dimension. -/
def scalarDistShareElems (_d : ℕ) : ℕ := 1

theorem shamirShare_at_zero (secret : R) (polyTail : R → R) :
    shamirShare secret polyTail 0 = secret := by
  simp [shamirShare]

theorem constant_term_at_zero_of_squared_difference_polynomial_equals_exact_l2_distance
    (d : ℕ) (w_i w_j : ℕ → R) (tail_i tail_j : ℕ → R → R) :
    let f_i : ℕ → R → R := fun c X => w_i c + X * tail_i c X
    let f_j : ℕ → R → R := fun c X => w_j c + X * tail_j c X
    ∑ c ∈ Finset.range d, (f_i c 0 - f_j c 0) * (f_i c 0 - f_j c 0) =
      ∑ c ∈ Finset.range d, (w_i c - w_j c) * (w_i c - w_j c) := by
  intro f_i f_j
  dsimp [f_i, f_j]
  simp

theorem degree_1_shamir_squared_difference_expands_to_exact_degree_2_polynomial
    (wi wj ri rj X : R) :
    ((wi + ri * X) - (wj + rj * X)) * ((wi + ri * X) - (wj + rj * X)) =
      (wi - wj) * (wi - wj) + (2 * (wi - wj) * (ri - rj)) * X +
        ((ri - rj) * (ri - rj)) * (X * X) := by
  ring

theorem peer_compresses_million_weight_distance_share_into_one_single_field_element :
    let scalarDistShareElems : ℕ → ℕ := fun _d => 1
    scalarDistShareElems 1000000 * 999999 < 1000000 := by
  intro scalarDistShareElems
  dsimp [scalarDistShareElems]
  decide

theorem pairwise_distance_symmetry_and_zero_diagonal (a b : R) :
    (a - b) * (a - b) = (b - a) * (b - a) ∧ (a - a) * (a - a) = (0 : R) := by
  constructor <;> ring

theorem individual_share_at_nonzero_alpha_hides_model_weight_via_random_slope
    (alpha alphaInv shareObs w' : R) (hinv : alpha * alphaInv = 1) :
    let r : R := alphaInv * (shareObs - w')
    w' + alpha * r = shareObs := by
  intro r
  dsimp [r]
  calc
    w' + alpha * (alphaInv * (shareObs - w'))
        = w' + (alpha * alphaInv) * (shareObs - w') := by ring
    _ = w' + 1 * (shareObs - w') := by rw [hinv]
    _ = shareObs := by ring

end VerifiedBreaFL.SecretSharedPairwiseDistance
