/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.InputOutput.IncrementalSmallGain
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped NNReal

namespace ControlTheory

noncomputable section

private def half : ℝ≥0 := 1 / 2
private def forward (x : ℝ) : ℝ := |x| / 2
private def feedback (x : ℝ) : ℝ := x / 2

private theorem forward_lipschitz : LipschitzWith half forward := by
  refine lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_
  have h₁ : |x| - |y| ≤ |x - y| := by
    have h := abs_add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith
  have h₂ : |y| - |x| ≤ |x - y| := by
    have h := abs_add_le (y - x) x
    rw [sub_add_cancel, abs_sub_comm y x] at h
    linarith
  have h : |(|x| - |y|)| ≤ |x - y| := abs_le.2 ⟨by linarith, h₁⟩
  simp only [Real.dist_eq, forward, half, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem feedback_lipschitz : LipschitzWith half feedback := by
  refine lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_
  simp only [Real.dist_eq, feedback, half, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem half_product_lt_one : half * half < 1 := by
  norm_num [half]

-- Independently computed solutions distinguish the negative feedback sign and nonlinear branch.
example : ∃ e y : ℝ → ℝ,
    (∀ r a b, (a = r - feedback b ∧ b = forward a) ↔ (a = e r ∧ b = y r)) ∧
    e 5 = 4 ∧ y 5 = 2 ∧ e (-3) = -4 ∧ y (-3) = 2 := by
  obtain ⟨e, y, heq, -, -, -⟩ :=
    incremental_small_gain forward_lipschitz feedback_lipschitz half_product_lt_one
  have hpos : (4 : ℝ) = 5 - feedback 2 ∧ (2 : ℝ) = forward 4 := by
    norm_num [forward, feedback]
  have hneg : (-4 : ℝ) = -3 - feedback 2 ∧ (2 : ℝ) = forward (-4) := by
    norm_num [forward, feedback]
  obtain ⟨e₁, y₁⟩ := (heq 5 4 2).1 hpos
  obtain ⟨e₂, y₂⟩ := (heq (-3) (-4) 2).1 hneg
  exact ⟨e,y,heq,e₁.symm,y₁.symm,e₂.symm,y₂.symm⟩

-- Two negative references attain both announced gain constants, not just upper bounds.
example : ∃ e y : ℝ → ℝ,
    (∀ r a b, (a = r - feedback b ∧ b = forward a) ↔ (a = e r ∧ b = y r)) ∧
    dist (e (-3)) (e (-6)) = (4 / 3 : ℝ) * dist (-3 : ℝ) (-6) ∧
    dist (y (-3)) (y (-6)) = (2 / 3 : ℝ) * dist (-3 : ℝ) (-6) := by
  obtain ⟨e, y, heq, -, -, -⟩ :=
    incremental_small_gain forward_lipschitz feedback_lipschitz half_product_lt_one
  have h₁ : (-4 : ℝ) = -3 - feedback 2 ∧ (2 : ℝ) = forward (-4) := by
    norm_num [forward, feedback]
  have h₂ : (-8 : ℝ) = -6 - feedback 4 ∧ (4 : ℝ) = forward (-8) := by
    norm_num [forward, feedback]
  obtain ⟨he₁, hy₁⟩ := (heq (-3) (-4) 2).1 h₁
  obtain ⟨he₂, hy₂⟩ := (heq (-6) (-8) 4).1 h₂
  refine ⟨e, y, heq, ?_, ?_⟩
  · rw [← he₁, ← he₂]
    norm_num [Real.dist_eq]
  · rw [← hy₁, ← hy₂]
    norm_num [Real.dist_eq]

-- A gain at zero cannot replace incremental gains. The identity forward map and the
-- witness feedback map admit two distinct errors for the same reference.
example : ∃ K : ℝ → ℝ, (∀ x, ‖K x‖ ≤ (1 / 2 : ℝ) * ‖x‖) ∧
    ¬ ∃! e : ℝ, e = 1 - K e := by
  obtain ⟨K, hK, e₁, e₂, hne, h₁, h₂⟩ := exists_pointwise_small_gain_not_unique
  refine ⟨K, hK, ?_⟩
  rintro ⟨e, -, he⟩
  exact hne ((he e₁ h₁).trans (he e₂ h₂).symm)

-- With unequal gains `g = 1/2`, `k = 1`, apply both returned bounds to arbitrary inputs.
example : ∃ e y : ℝ → ℝ,
    (∀ r a b, (a = r - b ∧ b = forward a) ↔ (a = e r ∧ b = y r)) ∧
    (∀ r s, dist (e r) (e s) ≤ 2 * dist r s) ∧
    (∀ r s, dist (y r) (y s) ≤ dist r s) := by
  obtain ⟨e, y, heq, he, hy, -⟩ := incremental_small_gain forward_lipschitz
    (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)) (by norm_num [half])
  refine ⟨e, y, heq, ?_, ?_⟩
  · intro r s
    have h : (1 - (half : ℝ) * ↑(1 : ℝ≥0))⁻¹ = (2 : ℝ) := by norm_num [half]
    simpa only [div_eq_mul_inv, h, mul_comm] using he r s
  · intro r s
    have h : (half : ℝ) / (1 - (half : ℝ) * ↑(1 : ℝ≥0)) = 1 := by norm_num [half]
    simpa only [h, one_mul] using hy r s

private def liftPair (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (f z.1, f z.2)

private theorem liftPair_lipschitz {f : ℝ → ℝ} (h : LipschitzWith half f) :
    LipschitzWith half (liftPair f) := by
  refine lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  change max (dist (f x.1) (f y.1)) (dist (f x.2) (f y.2)) ≤
    (half : ℝ) * max (dist x.1 y.1) (dist x.2 y.2)
  exact max_le
    ((h.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) half.coe_nonneg))
    ((h.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) half.coe_nonneg))

private def firstProjection : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem firstProjection_idempotent : firstProjection.comp firstProjection =
    firstProjection := by
  apply ContinuousLinearMap.ext
  intro z
  rfl

private theorem liftPair_causal (f : ℝ → ℝ) (z : ℝ × ℝ) :
    firstProjection (liftPair f z) = firstProjection (liftPair f (firstProjection z)) := rfl

-- Keeping a nontrivial prefix discards a second coordinate that the output would otherwise read.
example : ∃ e y : (ℝ × ℝ) → (ℝ × ℝ),
    (∀ r a b, (a = r - liftPair feedback b ∧ b = liftPair forward a) ↔ (a = e r ∧ b = y r)) ∧
    (∀ z, firstProjection (e z) = firstProjection (e (firstProjection z))) ∧
    (∀ z, firstProjection (y z) = firstProjection (y (firstProjection z))) ∧
    y (5, -3) = (2, 2) ∧ y (5, 0) = (2, 0) := by
  obtain ⟨e, y, heq, -, -, h⟩ := incremental_small_gain
    (liftPair_lipschitz forward_lipschitz) (liftPair_lipschitz feedback_lipschitz)
    half_product_lt_one
  obtain ⟨he, hy⟩ := h firstProjection firstProjection_idempotent
    (liftPair_causal forward) (liftPair_causal feedback)
  have h₁ : ((4, -4) : ℝ × ℝ) = (5, -3) - liftPair feedback (2, 2) ∧
      ((2, 2) : ℝ × ℝ) = liftPair forward (4, -4) := by
    constructor <;> apply Prod.ext <;> norm_num [liftPair, forward, feedback]
  have h₂ : ((4, 0) : ℝ × ℝ) = (5, 0) - liftPair feedback (2, 0) ∧
      ((2, 0) : ℝ × ℝ) = liftPair forward (4, 0) := by
    constructor <;> apply Prod.ext <;> norm_num [liftPair, forward, feedback]
  exact ⟨e, y, heq, he, hy, ((heq _ _ _).1 h₁).2.symm, ((heq _ _ _).1 h₂).2.symm⟩

end

end ControlTheory
