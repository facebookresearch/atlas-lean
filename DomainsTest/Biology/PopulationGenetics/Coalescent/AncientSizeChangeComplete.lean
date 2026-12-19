/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChangeComplete
import Mathlib.Tactic.NormNum

/-! # Tests for `AncientSizeChangeComplete` -/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.AncientSizeChangeComplete

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS (cumRate)
open Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
open WantedExt.Biology.PopulationGenetics.Coalescent.AncientSizeChangeWanted

/-- Concrete test window with unit background size, start `T = 1`, width `S = 2`,
and size multipliers `a = 1`, `b = 4` (so `(√b - √a)² / (a + b) = 1 / 5`). -/
private noncomputable def testWindow : Window where
  size := fun _ => 1
  start := 1
  width := 2
  a := 1
  b := 4
  size_pos := fun _ _ => zero_lt_one
  start_nonneg := zero_le_one
  width_pos := by norm_num
  a_pos := zero_lt_one
  b_pos := by norm_num

/-- Positive test for `ancientWindow_tv_sq_le` on `testWindow` with `L = 3`, yielding an
explicit positive bound `6 * exp(-1) * testWindow.windowFactor`. -/
example (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsPairTimeLaw (testWindow.history testWindow.a) P)
    (hQ : IsPairTimeLaw (testWindow.history testWindow.b) Q) :
    totalVariationDist (sampleLaw P 3) (sampleLaw Q 3) ^ 2 ≤
      6 * Real.exp (-1) * testWindow.windowFactor ∧
      0 < 6 * Real.exp (-1) * testWindow.windowFactor := by
  constructor
  · have h := ancientWindow_tv_sq_le testWindow P Q hP hQ 3
    have hcum : cumRate testWindow.size testWindow.start = 1 := by
      simp [cumRate, testWindow]
    rw [hcum] at h
    push_cast at h
    linarith
  · have hexp : Real.exp (-(testWindow.width / (2 * testWindow.size 0) *
        ((testWindow.a + testWindow.b) / (testWindow.a * testWindow.b)))) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num [testWindow]
    have hwf : 0 < testWindow.windowFactor := by
      unfold Window.windowFactor
      have h1 : 0 < 1 - Real.exp (-(testWindow.width / (2 * testWindow.size 0) *
          ((testWindow.a + testWindow.b) / (testWindow.a * testWindow.b)))) := by linarith
      have h2 : 0 < (√testWindow.a - √testWindow.b) ^ 2 / (testWindow.a + testWindow.b) := by
        have hsq : (√(1 : ℝ) - √(4 : ℝ)) ^ 2 = 1 := by
          rw [Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
        dsimp [testWindow]
        rw [hsq]
        norm_num
      exact mul_pos h1 h2
    have hpos : 0 < Real.exp (-1) := Real.exp_pos _
    positivity

/-- Positive test for `survivorCount_tv_sq_le` on `testWindow` with `L = 3`, `ell = 2`,
giving the explicit nonzero numerical bound `4 / 5`. -/
example (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsPairTimeLaw (testWindow.history testWindow.a) P)
    (hQ : IsPairTimeLaw (testWindow.history testWindow.b) Q)
    (hobs : sampleLaw P 3 (countEvent 3 testWindow.start 2) ≠ 0) :
    totalVariationDist (cond (sampleLaw P 3) (countEvent 3 testWindow.start 2))
        (cond (sampleLaw Q 3) (countEvent 3 testWindow.start 2)) ^ 2 ≤ 4 / 5 := by
  have h := survivorCount_tv_sq_le testWindow P Q hP hQ 3 2 hobs
  have hval : 2 * (2 : ℕ) *
      ((√testWindow.b - √testWindow.a) ^ 2 / (testWindow.a + testWindow.b)) = 4 / 5 := by
    dsimp [testWindow]
    rw [Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  linarith

/-- Genuine negative boundary test: without the `IsPairTimeLaw` hypotheses, two Dirac
probability measures supported in `(T, ∞)` (`δ₂` and `δ₃`) satisfy `hobs` for `L = 1, ell = 1`
yet have squared TV distance `1 > 2 / 5`, violating the bound of `survivorCount_tv_sq_le`
(and of `ancientWindow_tv_sq_le`). -/
example :
    ¬ (totalVariationDist
          (cond (sampleLaw (Measure.dirac (2 : ℝ)) 1) (countEvent 1 testWindow.start 1))
          (cond (sampleLaw (Measure.dirac (3 : ℝ)) 1) (countEvent 1 testWindow.start 1)) ^ 2 ≤
        2 * (1 : ℕ) *
          ((√testWindow.b - √testWindow.a) ^ 2 / (testWindow.a + testWindow.b))) := by
  have hval : 2 * (1 : ℕ) *
      ((√testWindow.b - √testWindow.a) ^ 2 / (testWindow.a + testWindow.b)) = 2 / 5 := by
    dsimp [testWindow]
    rw [Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hval]
  have hpi (c : ℝ) : sampleLaw (Measure.dirac c) 1 = Measure.dirac (fun _ : Fin 1 => c) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fin.prod_univ_one,
      Measure.dirac_apply' _ (hs 0)]
    by_cases h0 : c ∈ s 0
    · rw [Set.indicator_of_mem (fun i _ => by fin_cases i; exact h0), Set.indicator_of_mem h0]
      rfl
    · have hnot : (fun _ : Fin 1 => c) ∉ univ.pi s := fun h => h0 (h 0 (Set.mem_univ 0))
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h0]
  have hmem (c : ℝ) (hc : (1 : ℝ) < c) :
      (fun _ : Fin 1 => c) ∈ countEvent 1 testWindow.start 1 := by
    simp [countEvent, testWindow, hc]
  have hcond (c : ℝ) (hc : (1 : ℝ) < c) :
      cond (sampleLaw (Measure.dirac c) 1) (countEvent 1 testWindow.start 1) =
        Measure.dirac (fun _ : Fin 1 => c) := by
    rw [hpi c]
    ext s hs
    rw [cond_apply (measurableSet_countEvent 1 testWindow.start 1),
      Measure.dirac_apply' _ (measurableSet_countEvent 1 testWindow.start 1),
      Set.indicator_of_mem (hmem c hc), Pi.one_apply, inv_one, one_mul,
      Measure.dirac_apply' _ ((measurableSet_countEvent 1 testWindow.start 1).inter hs),
      Measure.dirac_apply' _ hs]
    by_cases hcs : (fun _ : Fin 1 => c) ∈ s
    · rw [Set.indicator_of_mem (Set.mem_inter (hmem c hc) hcs), Set.indicator_of_mem hcs]
    · rw [Set.indicator_of_notMem (fun h => hcs (Set.mem_of_mem_inter_right h)),
        Set.indicator_of_notMem hcs]
  simp only [hcond 2 (by norm_num), hcond 3 (by norm_num)]
  have hne : (fun _ : Fin 1 => (2 : ℝ)) ≠ (fun _ : Fin 1 => (3 : ℝ)) := by
    intro h
    have := congrFun h 0
    norm_num at this
  have htv : totalVariationDist (Measure.dirac (fun _ : Fin 1 => (2 : ℝ)))
      (Measure.dirac (fun _ : Fin 1 => (3 : ℝ))) = 1 := by
    rw [totalVariationDist_dirac, ite_eq_right_iff.2 (fun h => absurd h hne)]
  rw [htv]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.AncientSizeChangeComplete
