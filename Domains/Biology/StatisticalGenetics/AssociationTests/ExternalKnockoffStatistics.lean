/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.Knockoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # External magnitudes and finite knockoff thresholds

The reordering changes magnitudes, not the source of the sign. In particular
an externally large statistic cannot give a nonzero sign to a zero target
statistic. The filter uses the observed nonzero magnitude knots, not an
infimum over all real thresholds.

Source: Li, Ren, Sabatti and Sesia, <https://doi.org/10.1007/s13571-022-00297-y>,
Section 2.2, Eqs. (5)–(6), Proposition 2.1.
-/

@[expose] public section

open Finset
open MathlibExt.Probability.Statistics.MultipleTesting.Knockoff

namespace Domains.Biology.StatisticalGenetics.KnockoffTransfer

variable {p : ℕ}

/-- A real-valued sign with the zero case kept distinct from both coin signs.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.1. -/
noncomputable def statisticSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- The real sign is odd, including at zero.

Derived here by distinguishing the three possible sign classes.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.1. -/
theorem statisticSign_neg (x : ℝ) : statisticSign (-x) = -statisticSign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [statisticSign, h, h.le.not_gt, (neg_pos.mpr h)]
  · simp [statisticSign]
  · simp [statisticSign, h, h.le.not_gt, (neg_lt_zero.mpr h)]

/-- Positive scalar weighting preserves the three sign classes.

Derived here since positive multiplication preserves strict signs and zero.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.2 (sign preservation). -/
theorem statisticSign_pos_mul (a x : ℝ) (ha : 0 < a) : statisticSign (a * x) = statisticSign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h' := mul_neg_of_pos_of_neg ha h
    simp [statisticSign, h, h.le.not_gt, h', h'.le.not_gt]
  · simp [statisticSign]
  · simp [statisticSign, h, mul_pos ha h]

/-- Coordinatewise weighting by real multipliers; dividing by a positive
prior weight uses its reciprocal as multiplier.

Derived here as a sign-equivariant variant of external reordering.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.2. -/
noncomputable def scaleStatistics (a w : Fin p → ℝ) : Fin p → ℝ := fun j => a j * w j

/-- Holding the weights fixed commutes with every sign flip. Positivity is
needed for sign preservation, not for this equivariance identity.

Derived here coordinatewise from multiplication by a fixed scalar.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.1. -/
theorem scaleStatistics_flip (S : Finset (Fin p)) (a w : Fin p → ℝ) :
    scaleStatistics a (flipSigns S w) = flipSigns S (scaleStatistics a w) := by
  funext j
  by_cases hj : j ∈ S <;> simp [scaleStatistics, flipSigns, hj]

/-- Blend the magnitudes with weight `θ`, but use only the target sign.
This definition also applies when the target is zero, or when `θ=1` and the
external magnitude is zero. In both cases the output is zero.

Derived here by extending the paper's sign/magnitude prescription at zero.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.1. -/
noncomputable def linearReorder (θ : ℝ) (w ext : Fin p → ℝ) : Fin p → ℝ :=
  fun j => statisticSign (w j) * ((1 - θ) * |w j| + θ * |ext j|)

/-- A zero target is not turned into a rejection candidate by external data.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.1 (zero convention).
-/
theorem linearReorder_zero_target (θ : ℝ) (w ext : Fin p → ℝ) (j : Fin p) (h : w j = 0) :
    linearReorder θ w ext j = 0 := by simp [linearReorder, statisticSign, h]

/-- The blend of nonnegative magnitudes has exactly the prescribed absolute
value at nonzero targets, even if the blended magnitude is itself zero.

Derived here on the source's weight range; a zero target is handled separately.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.1. -/
theorem abs_linearReorder (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1) (w ext : Fin p → ℝ)
    (j : Fin p) (hj : w j ≠ 0) :
    |linearReorder θ w ext j| = (1 - θ) * |w j| + θ * |ext j| := by
  have hp : 0 ≤ (1 - θ) * |w j| + θ * |ext j| :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (abs_nonneg _))
      (mul_nonneg hθ.1 (abs_nonneg _))
  rw [linearReorder, abs_mul, abs_of_nonneg hp]
  rcases lt_or_gt_of_ne hj with h | h
  · simp [statisticSign, h, h.le.not_gt]
  · simp [statisticSign, h]

/-- If the blended magnitude is positive, the output has the target sign.
In particular a zero target does not obtain a sign from this operation.

Derived here by separating the positive, negative, and zero target signs.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.1. -/
theorem statisticSign_linearReorder (θ : ℝ) (w ext : Fin p → ℝ) (j : Fin p)
    (hp : 0 < (1 - θ) * |w j| + θ * |ext j|) :
    statisticSign (linearReorder θ w ext j) = statisticSign (w j) := by
  unfold linearReorder
  rw [mul_comm, statisticSign_pos_mul _ _ hp]
  rcases lt_trichotomy (w j) 0 with hl | hz | hr
  · norm_num [statisticSign, hl, hl.le.not_gt]
  · simp [statisticSign, hz]
  · norm_num [statisticSign, hr]

/-- Flipping target signs leaves the blended magnitudes unchanged and flips
exactly the corresponding reordered coordinates, with zeros left fixed.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.1. -/
theorem linearReorder_flip (θ : ℝ) (S : Finset (Fin p)) (w ext : Fin p → ℝ) :
    linearReorder θ (flipSigns S w) ext = flipSigns S (linearReorder θ w ext) := by
  funext j
  by_cases hj : j ∈ S <;> simp [linearReorder, flipSigns, hj, statisticSign_neg]

/-- Raising the count offset or lowering the target FDR can only increase
the threshold. This is not monotonicity in the statistic magnitudes.

Derived here by comparing the two finite sets of qualifying knots.

Source: Barber and Candès, <https://arxiv.org/abs/1404.5609>, Definitions 1–2. -/
theorem threshold_order {c d : ℕ} (hcd : c ≤ d) {q q' : ℝ} (hqq : q ≤ q')
    (w : Fin p → ℝ) : knockoffThreshold c q' w ≤ knockoffThreshold d q w := by
  apply Finset.inf_mono
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  refine ⟨hj.1, (le_trans ?_ hj.2).trans hqq⟩
  exact div_le_div_of_nonneg_right (add_le_add (Nat.cast_le.mpr hcd) le_rfl)
    (le_max_of_le_right zero_le_one)

/-- All equal statistics have identical selection status, also at a tied
threshold, where the filter uses the inclusive inequality.

Source: Barber and Candès, <https://arxiv.org/abs/1404.5609>, Definition 2. -/
theorem selection_tie (c : ℕ) (q : ℝ) (w : Fin p → ℝ) {j k : Fin p} (h : w j = w k) :
    j ∈ knockoffSelection c q w ↔ k ∈ knockoffSelection c q w := by
  simp [knockoffSelection, h]

end Domains.Biology.StatisticalGenetics.KnockoffTransfer
