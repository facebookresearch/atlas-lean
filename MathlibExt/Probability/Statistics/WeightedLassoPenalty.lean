/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Coordinate-weighted absolute-value penalty

A weighted lasso penalizes the coordinates of a coefficient vector separately. Zero weights
are allowed, so the penalty need not be a norm.
-/

@[expose] public section

namespace WeightedLasso

/-- On a finite index type, the coordinate penalty of a real vector `x` with real weights `w`
is the sum of `w j * |x j|`. This formula does not require the weights to be positive.

Sources: A. Shojaie and G. Michailidis, Bioinformatics (2010), doi:10.1093/bioinformatics/btq377,
§2.1, equation (3). -/
noncomputable def penalty {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ := ∑ j, w j * |x j|

/-- On a finite index type the weighted absolute-value penalty is nonnegative on every real
vector if every coordinate weight is nonnegative.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (3). -/
theorem penalty_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (x : ι → ℝ) :
    0 ≤ penalty w x := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (abs_nonneg _)

/-- On a finite index type, nonnegative real weights give a convex coordinate penalty
`x ↦ ∑ j, w j * |x j|` on the whole real vector space, including when some weights vanish.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (3). -/
theorem convexOn_penalty {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ConvexOn ℝ Set.univ (penalty w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [penalty, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  calc
    w j * |a * x j + b * y j| ≤ w j * (|a * x j| + |b * y j|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw j)
    _ = a * (w j * |x j|) + b * (w j * |y j|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      ring

/-- If `|g j| < c * w j` at every coordinate of a finite real vector and `v` is nonzero,
then its pairing with `g` is strictly below `c` times its weighted absolute-value penalty.
No separate sign assumptions on `w` and `c` are needed.

Sources: derived here for the zero-block score condition of Shojaie and Michailidis,
doi:10.1093/bioinformatics/btq377, Appendix A. -/
theorem sum_mul_lt_scaled_penalty {ι : Type*} [Fintype ι] {w g v : ι → ℝ} {c : ℝ}
    (hg : ∀ j, |g j| < c * w j) (hv : v ≠ 0) :
    ∑ j, v j * g j < c * penalty w v := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  simp only [penalty, Finset.mul_sum, ← mul_assoc]
  have hpair (j : ι) : v j * g j ≤ |g j| * |v j| := by
    simpa only [abs_mul, mul_comm |v j|] using le_abs_self (v j * g j)
  exact Finset.sum_lt_sum
    (fun j _ => (hpair j).trans (mul_le_mul_of_nonneg_right (hg j).le (abs_nonneg _)))
    ⟨k, Finset.mem_univ _, (hpair k).trans_lt (mul_lt_mul_of_pos_right (hg k) (abs_pos.mpr hk))⟩

end WeightedLasso
