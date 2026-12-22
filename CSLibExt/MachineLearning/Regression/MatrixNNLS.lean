/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.NonnegativeLeastSquares
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius

/-!
# Nonnegative matrix least squares with a shared design

Fix a real `n × k` response `M` and a `c × k` design `F`. Fit `H ≥ 0` by minimizing
`‖H * F - M‖²` in the Frobenius norm. In the column-stochastic model, `M` and `F`
are entrywise nonnegative and `∑ t, F t j = 1` for each `j`. These are restrictions on
**inputs**, not on the row sums of `H`; the separation and attainment proofs need neither
restriction. In each row the exact system has `k` equations in `c` unknowns, hence more
equations than unknowns precisely when `c < k`, independently of rank or consistency.

A joint minimizer is exactly a choice of a nonnegative least-squares minimizer in each row
for `Fᵀ`. The minimum is attained even for a deficient design. It is positive precisely
when the nonnegative exact system is infeasible. Injectivity of `Fᵀ.mulVec` (full column
rank) suffices for coefficient uniqueness; no converse for a fixed response is asserted.
-/

@[expose] public noncomputable section

namespace Cslib.MachineLearning.LeastSquares

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n c k : ℕ}

/-- A joint nonnegative least-squares fit of `M` with shared design `F` is an entrywise
nonnegative `H` that minimizes the squared Frobenius error `‖G * F - M‖²` over all
entrywise nonnegative matrices `G`. No equation `H * F = M` is assumed. -/
def IsMatrixNNLS (F : Matrix (Fin c) (Fin k) ℝ) (M : Matrix (Fin n) (Fin k) ℝ)
    (H : Matrix (Fin n) (Fin c) ℝ) : Prop :=
  (∀ i, 0 ≤ H i) ∧ IsMinOn (fun G : Matrix (Fin n) (Fin c) ℝ => ‖G * F - M‖ ^ 2)
    {G | ∀ i, 0 ≤ G i} H

/-- The joint squared Frobenius error is the sum of the ordinary residual sums of squares
with design `Fᵀ`, response `M i` and coefficients `H i`. -/
theorem frobenius_residual_sq_eq_sum_rss (F : Matrix (Fin c) (Fin k) ℝ)
    (M : Matrix (Fin n) (Fin k) ℝ) (H : Matrix (Fin n) (Fin c) ℝ) :
    ‖H * F - M‖ ^ 2 = ∑ i, rss Fᵀ (M i) (H i) := by
  rw [← Matrix.EckartYoungFrobenius.frobSq_eq_norm_sq, Matrix.EckartYoungFrobenius.frobSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rss_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Fᵀ *ᵥ H i) j = (H * F) i j := by
    change (∑ t, F t j * H i t) = ∑ t, H i t * F t j
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [h, Matrix.sub_apply]
  ring

/-- A matrix is a joint fit if and only if each row is feasible and minimizes the row RSS
for the transposed shared design. In particular, different rows may choose different
minimizers when the coefficients are not identifiable. -/
theorem isMatrixNNLS_iff_rows (F : Matrix (Fin c) (Fin k) ℝ) (M : Matrix (Fin n) (Fin k) ℝ)
    (H : Matrix (Fin n) (Fin c) ℝ) :
    IsMatrixNNLS F M H ↔ ∀ i, 0 ≤ H i ∧ IsMinOn (rss Fᵀ (M i)) (Set.Ici 0) (H i) := by
  classical
  constructor
  · rintro ⟨hH, hmin⟩ i
    refine ⟨hH i, isMinOn_iff.mpr fun v hv => ?_⟩
    -- Test joint optimality against the matrix with just row i replaced by v.
    have hG : ∀ j, 0 ≤ (H.updateRow i v) j := by
      intro j
      by_cases h : j = i
      · subst j
        simpa only [updateRow_self] using (show 0 ≤ v from hv)
      · rw [updateRow_ne h]
        exact hH j
    have hle := isMinOn_iff.mp hmin (H.updateRow i v) hG
    change ‖H * F - M‖ ^ 2 ≤ ‖H.updateRow i v * F - M‖ ^ 2 at hle
    rw [frobenius_residual_sq_eq_sum_rss, frobenius_residual_sq_eq_sum_rss] at hle
    let L (j : Fin n) := rss Fᵀ (M j)
    have splitSum (f : Fin n → ℝ) :
        ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hrest : ∑ j ∈ Finset.univ.erase i, L j ((H.updateRow i v) j) =
        ∑ j ∈ Finset.univ.erase i, L j (H j) := by
      exact Finset.sum_congr rfl fun j hj => by rw [updateRow_ne (Finset.ne_of_mem_erase hj)]
    change (∑ j, L j (H j)) ≤ ∑ j, L j ((H.updateRow i v) j) at hle
    rw [splitSum (fun j => L j (H j)), splitSum (fun j => L j ((H.updateRow i v) j)),
      hrest, updateRow_self] at hle
    change L i (H i) ≤ L i v
    linarith only [hle]
  · intro h
    refine ⟨fun i => (h i).1, isMinOn_iff.mpr fun G hG => ?_⟩
    change ‖H * F - M‖ ^ 2 ≤ ‖G * F - M‖ ^ 2
    rw [frobenius_residual_sq_eq_sum_rss, frobenius_residual_sq_eq_sum_rss]
    exact Finset.sum_le_sum fun i _ => isMinOn_iff.mp (h i).2 (G i) (hG i)

/-- For every finite real response and shared design, a joint nonnegative least-squares fit
exists, including when the transposed design has dependent columns. -/
theorem exists_isMatrixNNLS (F : Matrix (Fin c) (Fin k) ℝ) (M : Matrix (Fin n) (Fin k) ℝ) :
    ∃ H, IsMatrixNNLS F M H := by
  classical
  choose H hH hmin using fun i : Fin n => exists_nnls Fᵀ (M i)
  exact ⟨Matrix.of H, (isMatrixNNLS_iff_rows _ _ _).2 fun i => ⟨hH i, hmin i⟩⟩

/-- Any nonnegative solution to `H * F = M` attains the minimum. -/
theorem isMatrixNNLS_of_exact {F : Matrix (Fin c) (Fin k) ℝ} {M : Matrix (Fin n) (Fin k) ℝ}
    {H : Matrix (Fin n) (Fin c) ℝ} (hH : ∀ i, 0 ≤ H i) (hfit : H * F = M) :
    IsMatrixNNLS F M H := by
  refine ⟨hH, isMinOn_iff.mpr fun G _ => ?_⟩
  change ‖H * F - M‖ ^ 2 ≤ ‖G * F - M‖ ^ 2
  simpa only [hfit, sub_self, norm_zero, zero_pow two_ne_zero] using (sq_nonneg ‖G * F - M‖)

/-- At a joint minimum, the squared error is positive exactly when the exact system has
no entrywise nonnegative solution. -/
theorem IsMatrixNNLS.residual_pos_iff {F : Matrix (Fin c) (Fin k) ℝ}
    {M : Matrix (Fin n) (Fin k) ℝ} {H : Matrix (Fin n) (Fin c) ℝ} (hH : IsMatrixNNLS F M H) :
    0 < ‖H * F - M‖ ^ 2 ↔ ¬ ∃ G : Matrix (Fin n) (Fin c) ℝ, (∀ i, 0 ≤ G i) ∧ G * F = M := by
  constructor
  · rintro hp ⟨G, hG, he⟩
    have hle := isMinOn_iff.mp hH.2 G hG
    change ‖H * F - M‖ ^ 2 ≤ ‖G * F - M‖ ^ 2 at hle
    rw [he, sub_self, norm_zero, zero_pow two_ne_zero] at hle
    exact (not_lt_of_ge hle) hp
  · intro h
    have hne : H * F ≠ M := fun he => h ⟨H, hH.1, he⟩
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _

-- The midpoint of two feasible coefficient vectors is feasible. Optimality there forces
-- their fitted vectors to agree, even though their coefficients may differ.
private theorem nnls_mulVec_eq {X : Matrix (Fin k) (Fin c) ℝ} {y : Fin k → ℝ}
    {u v : Fin c → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hmin : IsMinOn (rss X y) (Set.Ici 0) u) (hmin' : IsMinOn (rss X y) (Set.Ici 0) v) :
    X *ᵥ u = X *ᵥ v := by
  let d := v - u
  have hend : u + d = v := by dsimp [d]; abel
  have hmid : 0 ≤ u + (1 / 2 : ℝ) • d := by
    intro t
    change 0 ≤ u t + 1 / 2 * (v t - u t)
    linarith [hu t, hv t]
  have hm := isMinOn_iff.mp hmin (u + (1 / 2 : ℝ) • d) hmid
  rw [rss_add X y u ((1 / 2 : ℝ) • d)] at hm
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hm
  have he := rss_add X y u d
  rw [hend] at he
  have hvu := isMinOn_iff.mp hmin' u hu
  have hq : 0 ≤ (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by simpa using dotProduct_star_self_nonneg (X *ᵥ d)
  have hz : (X *ᵥ d) ⬝ᵥ (X *ᵥ d) = 0 := by linarith only [hm, he, hvu, hq]
  have hzero := dotProduct_self_eq_zero.mp hz
  change X *ᵥ (v - u) = 0 at hzero
  rw [mulVec_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- If the transposed design has full column rank (its multiplication map is injective),
there is exactly one nonnegative coefficient matrix minimizing the joint loss. -/
theorem existsUnique_isMatrixNNLS_of_injective (F : Matrix (Fin c) (Fin k) ℝ)
    (M : Matrix (Fin n) (Fin k) ℝ) (hinj : Function.Injective Fᵀ.mulVec) :
    ∃! H, IsMatrixNNLS F M H := by
  obtain ⟨H, hH⟩ := exists_isMatrixNNLS F M
  refine ⟨H, hH, fun G hG => ?_⟩
  funext i
  obtain ⟨hu, hmin⟩ := (isMatrixNNLS_iff_rows _ _ _).mp hG i
  obtain ⟨hv, hmin'⟩ := (isMatrixNNLS_iff_rows _ _ _).mp hH i
  exact hinj (nnls_mulVec_eq hu hv hmin hmin')

end Cslib.MachineLearning.LeastSquares
