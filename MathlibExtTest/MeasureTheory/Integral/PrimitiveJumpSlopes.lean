/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.PrimitiveJumpSlopes
import Mathlib.Tactic.NormNum

open Set Filter Function RealAnalysis
open scoped Topology

-- The primitive of a unit step has unequal slopes at the jump, independently of the
-- lower integration limit. In particular, it has no two-sided derivative there.
example (a : ℝ) :
    let F := fun y : ℝ => ∫ t in a..y, if t < 0 then (0 : ℝ) else 1
    HasDerivWithinAt F 0 (Iic 0) 0 ∧ HasDerivWithinAt F 1 (Ici 0) 0 ∧
      ¬ DifferentiableAt ℝ F 0 := by
  let f (t : ℝ) : ℝ := if t < 0 then 0 else 1
  have hm : Monotone f := by
    intro u v huv
    dsimp [f]; split_ifs <;> simp_all
    linarith
  have hL : leftLim f 0 = 0 := leftLim_eq_of_tendsto <| tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht using (ite_eq_left (show t < 0 from ht)).symm)
  have hR : rightLim f 0 = 1 := rightLim_eq_of_tendsto <| tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht using (ite_eq_right (not_lt.mpr ht.le)).symm)
  obtain ⟨hl, hr⟩ := primitive_oneSidedDerivs hm a 0
  rw [hL] at hl
  rw [hR] at hr
  refine ⟨hl, hr, fun h => ?_⟩
  have hv := ((hl.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0))).trans
    ((h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hr.derivWithin (uniqueDiffWithinAt_Ici 0)))
  norm_num at hv

-- The rational set is countable and dense; all derivatives here are ordinary derivatives
-- of the function on the real line (also at zero and one).
example : ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x, DifferentiableAt ℝ F x ↔ x ∉ range ((↑) : ℚ → ℝ) := by
  obtain ⟨f, _, _, hc, h⟩ := exists_monotone_primitive_with_corners (countable_range ((↑) : ℚ → ℝ))
  exact ⟨_, hc, h⟩

-- Both endpoints rule out an inward derivative, and an interior rational rules out
-- a relative derivative on the same domain for the very same function.
example : ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧
    (¬ DifferentiableWithinAt ℝ F (Icc 0 1) 0) ∧
    (¬ DifferentiableWithinAt ℝ F (Icc 0 1) 1) ∧
    ¬ DifferentiableWithinAt ℝ F (Icc 0 1) (1 / 2) := by
  obtain ⟨F, hc, hq⟩ := exists_continuousOn_not_differentiableWithinAt_rationals
  exact ⟨F, hc, by simpa using hq 0 (by norm_num [mem_Icc]),
    by simpa using hq 1 (by norm_num [mem_Icc]),
    by simpa using hq (1 / 2) (by norm_num [mem_Icc])⟩

-- A smooth integrand on the given interval satisfies the forward and reverse implication
-- without any monotonicity or continuity assumption outside it.
example {f : ℝ → ℝ} (hf : EqOn f id (Icc 0 1)) :
    DifferentiableAt ℝ (fun y => ∫ t in (0 : ℝ)..y, f t) (1 / 2) := by
  have hm : MonotoneOn f (Icc 0 1) := fun u hu v hv huv => by
    simpa only [hf hu, hf hv, id_eq] using huv
  have hc : ContinuousOn f (Icc 0 1) := continuous_id.continuousOn.congr hf
  apply (differentiableAt_primitive_iff_continuousAt hm (by norm_num [mem_Ioo])).mpr
  exact hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
