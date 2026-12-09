/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.TCellExpansion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.ExponentialGrowth

/-!
# Tests for programmed T-cell expansion and asymptotic memory scaling

A hand-checked piecewise-exponential solution with `Ton = 1`, `E0 = 2`,
`rho = 3`, `deltaE = 4`, `fM = 5` witnessing that the hypotheses of
`programmed_tcell_expansion_memory_scaling` are satisfiable, and one example
per conclusion clause on that instance: the peak value, the global maximum,
its uniqueness, the contraction trajectories of `E` and `M` (evaluated also at
`t = 2`), the extinction of `E`, and the two forms of the asymptotic memory
limit, plus the strict peak exceedance `testE 0 < testE 1`.
-/

open Set Filter Topology

namespace DomainsTest.Biology.TCellExpansion

open Domains.Biology.Physiology.TCellExpansion

open MathlibExt.Analysis.ODE.ExponentialGrowth

/-- The effector trajectory of the test instance: expansion `2 * exp (3 * t)`
for `t < 1`, contraction from the peak `2 * exp 3` afterwards. -/
noncomputable def testE : ℝ → ℝ := fun t =>
  if t < 1 then 2 * Real.exp (3 * t)
  else 2 * Real.exp 3 * Real.exp (-(4 + 5) * (t - 1))

/-- The memory trajectory of the test instance: zero during expansion, then
the saturating exponential towards `5 / (4 + 5)` of the peak. -/
noncomputable def testM : ℝ → ℝ := fun t =>
  if t < 1 then 0
  else 5 / (4 + 5) * (2 * Real.exp 3) * (1 - Real.exp (-(4 + 5) * (t - 1)))

/-- Initial effector pool of the test instance. -/
private theorem testE_init : testE 0 = 2 := by
  simp only [testE, (zero_lt_one : (0 : ℝ) < 1), mul_zero, Real.exp_zero,
    mul_one, ite_true]

/-- Initial memory pool of the test instance. -/
private theorem testM_init : testM 0 = 0 := by
  simp only [testM, (zero_lt_one : (0 : ℝ) < 1), ite_true]

/-- Expansion-phase effector equation of the test instance. -/
private theorem testE_exp : ∀ t ∈ Set.Ico (0 : ℝ) 1,
    HasDerivWithinAt testE (3 * testE t) (Set.Ico (0 : ℝ) 1) t := by
  intro t ht
  have hval : testE t = 2 * Real.exp (3 * t) := by
    simp only [testE, ht.2, ite_true]
  rw [hval]
  have hbase : HasDerivWithinAt (fun u : ℝ => 2 * Real.exp (3 * u))
      (3 * (2 * Real.exp (3 * t))) (Set.Ico (0 : ℝ) 1) t :=
    (expGrowthPath_hasDerivAt 2 3 t).hasDerivWithinAt
  have hev : testE =ᶠ[𝓝[Set.Ico (0 : ℝ) 1] t]
      (fun u : ℝ => 2 * Real.exp (3 * u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [testE, (mem_Ico.mp hu).2, ite_true]
  exact hbase.congr_of_eventuallyEq hev hval

/-- Expansion-phase memory equation of the test instance. -/
private theorem testM_exp : ∀ t ∈ Set.Ico (0 : ℝ) 1,
    HasDerivWithinAt testM 0 (Set.Ico (0 : ℝ) 1) t := by
  intro t ht
  have hval : testM t = 0 := by
    simp only [testM, ht.2, ite_true]
  have hbase : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ico (0 : ℝ) 1) t :=
    (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  have hev : testM =ᶠ[𝓝[Set.Ico (0 : ℝ) 1] t] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [testM, (mem_Ico.mp hu).2, ite_true]
  exact hbase.congr_of_eventuallyEq hev hval

/-- Contraction-phase effector equation of the test instance. -/
private theorem testE_con : ∀ t ∈ Set.Ici (1 : ℝ),
    HasDerivWithinAt testE (-(4 + 5) * testE t) (Set.Ici (1 : ℝ)) t := by
  intro t ht
  have hge : (1 : ℝ) ≤ t := ht
  have hval : testE t = 2 * Real.exp 3 * Real.exp (-(4 + 5) * (t - 1)) := by
    simp only [testE, (not_lt.mpr hge), ite_false]
  rw [hval]
  have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hinner : HasDerivAt (fun u : ℝ => (-(4 + 5)) * (u - 1)) (-(4 + 5)) t :=
    (hsub.const_mul (-(4 + 5))).congr_deriv (by ring)
  have hexp := hinner.exp
  have hmul := hexp.const_mul (2 * Real.exp 3)
  have hbase : HasDerivWithinAt
      (fun u : ℝ => 2 * Real.exp 3 * Real.exp (-(4 + 5) * (u - 1)))
      ((-(4 + 5)) * (2 * Real.exp 3 * Real.exp (-(4 + 5) * (t - 1))))
      (Set.Ici (1 : ℝ)) t := by
    have h := hmul.congr_deriv (by ring : (2 * Real.exp 3) *
      (Real.exp ((-(4 + 5)) * (t - 1)) * (-(4 + 5))) =
      (-(4 + 5)) * (2 * Real.exp 3 * Real.exp (-(4 + 5) * (t - 1))))
    exact h.hasDerivWithinAt
  have hev : testE =ᶠ[𝓝[Set.Ici (1 : ℝ)] t]
      (fun u : ℝ => 2 * Real.exp 3 * Real.exp (-(4 + 5) * (u - 1))) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hge' : (1 : ℝ) ≤ u := hu
    simp only [testE, (not_lt.mpr hge'), ite_false]
  exact hbase.congr_of_eventuallyEq hev hval

/-- Contraction-phase memory equation of the test instance. -/
private theorem testM_con : ∀ t ∈ Set.Ici (1 : ℝ),
    HasDerivWithinAt testM (5 * testE t) (Set.Ici (1 : ℝ)) t := by
  intro t ht
  have hge : (1 : ℝ) ≤ t := ht
  have hvalM : testM t = 5 / (4 + 5) * (2 * Real.exp 3) *
      (1 - Real.exp (-(4 + 5) * (t - 1))) := by
    simp only [testM, (not_lt.mpr hge), ite_false]
  have hvalE : testE t = 2 * Real.exp 3 * Real.exp (-(4 + 5) * (t - 1)) := by
    simp only [testE, (not_lt.mpr hge), ite_false]
  rw [hvalE]
  have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hinner : HasDerivAt (fun u : ℝ => (-(4 + 5)) * (u - 1)) (-(4 + 5)) t :=
    (hsub.const_mul (-(4 + 5))).congr_deriv (by ring)
  have hexp : HasDerivAt (fun u : ℝ => Real.exp ((-(4 + 5)) * (u - 1)))
      (Real.exp ((-(4 + 5)) * (t - 1)) * (-(4 + 5))) t :=
    hinner.exp
  have hsub2 : HasDerivAt (fun u : ℝ => 1 - Real.exp ((-(4 + 5)) * (u - 1)))
      (0 - Real.exp ((-(4 + 5)) * (t - 1)) * (-(4 + 5))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  have hmul := hsub2.const_mul (5 / (4 + 5) * (2 * Real.exp 3))
  have hderiv : (5 / (4 + 5) * (2 * Real.exp 3)) *
      (0 - Real.exp ((-(4 + 5)) * (t - 1)) * (-(4 + 5)))
      = 5 * (2 * Real.exp 3 * Real.exp ((-(4 + 5)) * (t - 1))) := by
    field_simp
    ring
  have hbase : HasDerivWithinAt
      (fun u : ℝ => 5 / (4 + 5) * (2 * Real.exp 3) *
        (1 - Real.exp (-(4 + 5) * (u - 1))))
      (5 * (2 * Real.exp 3 * Real.exp (-(4 + 5) * (t - 1))))
      (Set.Ici (1 : ℝ)) t :=
    (hmul.congr_deriv hderiv).hasDerivWithinAt
  have hev : testM =ᶠ[𝓝[Set.Ici (1 : ℝ)] t]
      (fun u : ℝ => 5 / (4 + 5) * (2 * Real.exp 3) *
        (1 - Real.exp (-(4 + 5) * (u - 1)))) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hge' : (1 : ℝ) ≤ u := hu
    simp only [testM, (not_lt.mpr hge'), ite_false]
  exact hbase.congr_of_eventuallyEq hev hvalM

/-- Continuity of the test effector trajectory at the switch. -/
private theorem testE_cont : ContinuousAt testE 1 := by
  have hfl : ContinuousAt (fun u : ℝ => 2 * Real.exp (3 * u)) 1 := by fun_prop
  have hfr : ContinuousAt
      (fun u : ℝ => 2 * Real.exp 3 * Real.exp (-(4 + 5) * (u - 1))) 1 := by
    fun_prop
  show Tendsto testE (nhds 1) (nhds (testE 1))
  have hfl' : Tendsto (fun u : ℝ => 2 * Real.exp (3 * u)) (nhds 1)
      (nhds (testE 1)) := by
    have h : (fun u : ℝ => 2 * Real.exp (3 * u)) 1 = testE 1 := by simp [testE]
    rw [← h]
    exact hfl
  have hfr' : Tendsto (fun u : ℝ => 2 * Real.exp 3 * Real.exp (-(4 + 5) * (u - 1)))
      (nhds 1) (nhds (testE 1)) := by
    have h : (fun u : ℝ => 2 * Real.exp 3 * Real.exp (-(4 + 5) * (u - 1))) 1
        = testE 1 := by simp [testE]
    rw [← h]
    exact hfr
  rw [tendsto_def]
  intro s hs
  have h1 := hfl' hs
  have h2 := hfr' hs
  refine mem_of_superset (inter_mem h1 h2) (fun t ht => ?_)
  obtain ⟨ht1, ht2⟩ := ht
  simp only [mem_preimage] at ht1 ht2 ⊢
  by_cases h : t < 1
  · rw [show testE t = 2 * Real.exp (3 * t) from by
      simp only [testE, h, ite_true]]
    exact ht1
  · rw [show testE t = 2 * Real.exp 3 * Real.exp (-(4 + 5) * (t - 1)) from by
      simp only [testE, h, ite_false]]
    exact ht2

/-- Continuity of the test memory trajectory at the switch. -/
private theorem testM_cont : ContinuousAt testM 1 := by
  have hfl : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 1 := continuousAt_const
  have hfr : ContinuousAt
      (fun u : ℝ => 5 / (4 + 5) * (2 * Real.exp 3) *
        (1 - Real.exp (-(4 + 5) * (u - 1)))) 1 := by
    fun_prop
  show Tendsto testM (nhds 1) (nhds (testM 1))
  have hfl' : Tendsto (fun _ : ℝ => (0 : ℝ)) (nhds 1) (nhds (testM 1)) := by
    have h : (fun _ : ℝ => (0 : ℝ)) 1 = testM 1 := by simp [testM]
    rw [← h]
    exact hfl
  have hfr' : Tendsto (fun u : ℝ => 5 / (4 + 5) * (2 * Real.exp 3) *
      (1 - Real.exp (-(4 + 5) * (u - 1)))) (nhds 1) (nhds (testM 1)) := by
    have h : (fun u : ℝ => 5 / (4 + 5) * (2 * Real.exp 3) *
        (1 - Real.exp (-(4 + 5) * (u - 1)))) 1 = testM 1 := by simp [testM]
    rw [← h]
    exact hfr
  rw [tendsto_def]
  intro s hs
  have h1 := hfl' hs
  have h2 := hfr' hs
  refine mem_of_superset (inter_mem h1 h2) (fun t ht => ?_)
  obtain ⟨ht1, ht2⟩ := ht
  simp only [mem_preimage] at ht1 ht2 ⊢
  by_cases h : t < 1
  · rw [show testM t = 0 from by simp only [testM, h, ite_true]]
    exact ht1
  · rw [show testM t = 5 / (4 + 5) * (2 * Real.exp 3) *
        (1 - Real.exp (-(4 + 5) * (t - 1))) from by simp only [testM, h, ite_false]]
    exact ht2

/-- The theorem applied to the test instance. -/
private theorem test_result :
    testE 1 = 2 * Real.exp (3 * 1)
      ∧ (∀ t, 0 ≤ t → testE t ≤ testE 1)
      ∧ (∀ t, 0 ≤ t → testE t = testE 1 → t = 1)
      ∧ (∀ t, 1 ≤ t → testE t = testE 1 * Real.exp (-(4 + 5) * (t - 1)))
      ∧ (∀ t, 1 ≤ t →
        testM t = 5 / (4 + 5) * testE 1 * (1 - Real.exp (-(4 + 5) * (t - 1))))
      ∧ Tendsto testE atTop (nhds 0)
      ∧ Tendsto testM atTop (nhds (5 / (4 + 5) * testE 1))
      ∧ Tendsto testM atTop (nhds (5 / (4 + 5) * 2 * Real.exp (3 * 1))) :=
  programmed_tcell_expansion_memory_scaling 1 2 3 4 5 testE testM
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    testE_init testM_init testE_exp testM_exp testE_con testM_con testE_cont
    testM_cont

/-- Peak value on the test instance: `testE 1 = 2 * Real.exp 3`. -/
example : testE 1 = 2 * Real.exp 3 := by
  simpa using test_result.1

/-- The peak is a global maximum on the test instance. -/
example : ∀ t, 0 ≤ t → testE t ≤ testE 1 := test_result.2.1

/-- The peak is the unique maximizer on the test instance. -/
example : ∀ t, 0 ≤ t → testE t = testE 1 → t = 1 := test_result.2.2.1

/-- Contraction trajectory of `E` on the test instance. -/
example : ∀ t, 1 ≤ t →
    testE t = testE 1 * Real.exp (-(4 + 5) * (t - 1)) :=
  test_result.2.2.2.1

/-- Contraction trajectory of `M` on the test instance. -/
example : ∀ t, 1 ≤ t →
    testM t = 5 / (4 + 5) * testE 1 * (1 - Real.exp (-(4 + 5) * (t - 1))) :=
  test_result.2.2.2.2.1

/-- Extinction of `E` on the test instance. -/
example : Tendsto testE atTop (nhds 0) := test_result.2.2.2.2.2.1

/-- Asymptotic memory limit on the test instance. -/
example : Tendsto testM atTop (nhds (5 / (4 + 5) * testE 1)) :=
  test_result.2.2.2.2.2.2.1

/-- Asymptotic memory limit on the test instance, in closed form. -/
example : Tendsto testM atTop (nhds (5 / (4 + 5) * 2 * Real.exp 3)) := by
  simpa using test_result.2.2.2.2.2.2.2

/-- Effector value at `t = 2` from the contraction formula. -/
example : testE 2 = testE 1 * Real.exp (-(4 + 5) * (2 - 1)) :=
  test_result.2.2.2.1 2 (by norm_num)

/-- Memory value at `t = 2` from the contraction formula. -/
example : testM 2
    = 5 / (4 + 5) * testE 1 * (1 - Real.exp (-(4 + 5) * (2 - 1))) :=
  test_result.2.2.2.2.1 2 (by norm_num)

/-- The peak strictly exceeds the initial pool on the test instance. -/
example : testE 0 < testE 1 := by
  have hpeak : testE 1 = 2 * Real.exp 3 := by simpa using test_result.1
  rw [testE_init, hpeak]
  have hexp : (1 : ℝ) < Real.exp 3 := by
    have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 3 by norm_num)
    rwa [Real.exp_zero] at h
  have h2 : (0 : ℝ) < 2 := by norm_num
  calc (2 : ℝ) = 2 * 1 := (mul_one _).symm
    _ < 2 * Real.exp 3 := mul_lt_mul_of_pos_left hexp h2

end DomainsTest.Biology.TCellExpansion
