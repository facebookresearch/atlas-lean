/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQCompact.CappedMaximizer
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for `JQCompact.Chop`, `JQCompact.ChopCapped`, and `JQCompact.CappedMaximizer`

Tests compactness, continuity, existence of a capped lexicographic maximizer on a concrete
feasible single-buyer triangular curve `r(q) = min q (1 - q)` with `a = 1/2` and `r₀ = 0`, and
standard axioms on the public theorems of all three modules.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.JQCompact

namespace MathlibExtTest.GameTheory.MechanismDesign.JQCompact.CappedMaximizer

private noncomputable def triHalf (q : ℝ) : ℝ := min q (1 - q)

private theorem triHalf_concave : ConcaveOn ℝ (Icc 0 1) triHalf :=
  (concaveOn_id (convex_Icc 0 1)).inf
    ((concaveOn_const (1 : ℝ) (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)))

private theorem triHalf_cont : ContinuousOn triHalf (Icc 0 1) := by
  unfold triHalf; fun_prop

private theorem triHalf_mono : MonotoneOn triHalf (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hx' : triHalf x = x := min_eq_left (by linarith [hx.2])
  have hy' : triHalf y = y := min_eq_left (by linarith [hy.2])
  rw [hx', hy']; exact hxy

private theorem triHalf_lin : ∀ q ∈ Icc (1 / 2 : ℝ) 1,
    triHalf q = triHalf (1 / 2) * (1 - q) / (1 - 1 / 2) := by
  intro q hq
  have h1 : triHalf q = 1 - q := min_eq_right (by linarith [hq.1])
  have h2 : triHalf (1 / 2) = 1 / 2 := by norm_num [triHalf]
  rw [h1, h2]; ring

/-- Concrete feasibility and existence of a capped lexicographic maximizer for `triHalf` with
`r₀ = 0`: every price `p > 1` earns at most `1/2 ≤ 1`. -/
example : ∃ x, IsLexMax (fun _ : Fin 1 => triHalf) (fun _ => 1 / 2) 0 x := by
  refine exists_isLexMax_of_base (fun _ => triHalf_cont)
    (fun _ => ⟨by norm_num, by norm_num⟩) le_rfl
    (fun _ => by norm_num [triHalf]) (fun _ => by norm_num [triHalf])
    (fun _ => triHalf_mono) fun p hp => ?_
  have hF0 : (chopLaws (fun _ : Fin 1 => triHalf) (fun _ => 1 / 2) 0
      (fun _ => (triHalf 0, 0)) 0 : Measure ℝ).real (Iio p) = 1 := by
    rw [chopLaws_zero]
    simp only [Finset.sum_const_zero, add_zero, zero_mul]
    change (valueLaw fun _ : ℝ => (0 : ℝ)).real (Iio p) = 1
    rw [valueLaw_real_Iio (concaveOn_const (0 : ℝ) (convex_Icc 0 1)) continuousOn_const le_rfl]
    have hsq : sellQuantile (fun _ : ℝ => (0 : ℝ)) p = 0 := by
      refine le_antisymm (csSup_le ⟨0, zero_mem_sellSet le_rfl p⟩ ?_)
        (sellQuantile_mem continuousOn_const le_rfl p).1.1
      rintro q ⟨hq, hqp⟩
      by_contra hpos; push Not at hpos; nlinarith
    rw [hsq, sub_zero]
  have hF1 : 1 - 1 / p ≤ (chopLaws (fun _ : Fin 1 => triHalf) (fun _ => 1 / 2) 0
      (fun _ => (triHalf 0, 0)) 1 : Measure ℝ).real (Iio p) := by
    have hsh := hullChop_shape (c := triHalf 0) (d := 0) triHalf_concave triHalf_cont (by norm_num [triHalf])
      (by norm_num) (by norm_num) triHalf_mono triHalf_lin le_rfl (by norm_num [triHalf])
      (by norm_num [triHalf])
    have hhc := hullChop_eqOn_self triHalf_concave triHalf_cont (by norm_num [triHalf])
      (by norm_num) (by norm_num) triHalf_mono triHalf_lin
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, chopLaws_succ]
    change 1 - 1 / p ≤ (valueLaw (hullChop triHalf (1 / 2) (triHalf 0) 0)).real (Iio p)
    rw [valueLaw_real_Iio hsh.1 hsh.2.1 hsh.2.2.2.1]
    have hsq : sellQuantile (hullChop triHalf (1 / 2) (triHalf 0) 0) p ≤ 1 / p := by
      refine csSup_le ⟨0, zero_mem_sellSet hsh.2.2.2.1 p⟩ fun q hq => ?_
      have hq2 : p * q ≤ triHalf q := by have := hq.2; rwa [hhc hq.1] at this
      have hle : triHalf q ≤ 1 / 2 := by
        unfold triHalf
        by_cases hq2 : q ≤ 1 / 2
        · linarith [min_le_left q (1 - q)]
        · linarith [min_le_right q (1 - q)]
      rw [le_div_iff₀ (by linarith)]; linarith [hq2, hle]
    linarith
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two, hF0, one_mul]
  have hp0 : 0 < p := by linarith
  have : p * (1 - (1 - 1 / p)) = 1 := by field_simp; ring
  nlinarith

#print axioms isCompact_chopAdmissible
#print axioms continuous_chopLaws
#print axioms isCompact_chopCapped
#print axioms exists_isLexMax_of_base
#print axioms exists_one_lt_integral_anonymousReceipt_of_raise
#print axioms exists_lt_chord_of_lt
#print axioms exists_one_lt_integral_anonymousReceipt_of_raise_of_continuousOn

end MathlibExtTest.GameTheory.MechanismDesign.JQCompact.CappedMaximizer
