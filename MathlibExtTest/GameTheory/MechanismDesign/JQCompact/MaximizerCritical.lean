/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQCompact.MaximizerCritical
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the right-derivative and `1 / √3` critical bounds at the capped maximizer

Checks `endpoint_sum_le_one_of_mem_chopCapped` on an empty ordinary-buyer family with `r₀ = 0`
and guards with `#guard_msgs` that all six public theorems across `MaximizerDerivative` and
`MaximizerCritical` depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQCompact.MaximizerCritical

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.JQCompact

private theorem endpoint_sum_empty_zero :
    ((0 : ℝ) + ∑ i : Fin 0, (Fin.elim0 i : ℝ × ℝ).2) +
      ∑ i : Fin 0, hullChop (Fin.elim0 i) (Fin.elim0 i) (Fin.elim0 i : ℝ × ℝ).1
        (Fin.elim0 i : ℝ × ℝ).2 0 ≤ 1 := by
  have hx : (Fin.elim0 : Fin 0 → ℝ × ℝ) ∈
      chopCapped (n := 0) Fin.elim0 Fin.elim0 0 := by
    refine ⟨⟨fun i => i.elim0, fun p hp => ?_⟩, fun i => i.elim0⟩
    have hF0 : (chopLaws (n := 0) Fin.elim0 Fin.elim0 0 Fin.elim0 0 : Measure ℝ).real
        (Iio p) = 1 := by
      rw [chopLaws_zero]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_mul]
      change (valueLaw fun _ : ℝ => (0 : ℝ)).real (Iio p) = 1
      rw [valueLaw_real_Iio (concaveOn_const (0 : ℝ) (convex_Icc 0 1)) continuousOn_const le_rfl]
      have hsq : sellQuantile (fun _ : ℝ => (0 : ℝ)) p = 0 := by
        refine le_antisymm (csSup_le ⟨0, zero_mem_sellSet le_rfl p⟩ ?_)
          (sellQuantile_mem continuousOn_const le_rfl p).1.1
        rintro q ⟨_, hqp⟩
        by_contra hpos; push Not at hpos; nlinarith
      rw [hsq, sub_zero]
    rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, hF0]
    norm_num
  exact endpoint_sum_le_one_of_mem_chopCapped (n := 0)
    (r := Fin.elim0) (a := Fin.elim0) (r₀ := 0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) le_rfl hx

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQCompact.hasDerivWithinAt_zero_of_isLexMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivWithinAt_zero_of_isLexMax

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQCompact.inv_sqrt_three_lt_of_isLexMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_sqrt_three_lt_of_isLexMax

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQCompact.inv_sqrt_three_lt_of_isLexMax_of_sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_sqrt_three_lt_of_isLexMax_of_sum_eq_one

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQCompact.endpoint_sum_le_one_of_mem_chopCapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_sum_le_one_of_mem_chopCapped

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQCompact.inv_sqrt_three_lt_of_isLexMax_of_exists_lt_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_sqrt_three_lt_of_isLexMax_of_exists_lt_cap

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQCompact.inv_sqrt_three_lt_of_isLexMax_of_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_sqrt_three_lt_of_isLexMax_of_one_lt

end MathlibExtTest.GameTheory.MechanismDesign.JQCompact.MaximizerCritical
