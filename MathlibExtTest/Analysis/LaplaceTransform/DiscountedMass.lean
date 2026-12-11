/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LaplaceTransform.DiscountedMass
import MathlibExt.Analysis.LaplaceTransform.SpeedConcavity

open MeasureTheory Real Set EulerLotka

-- Deterministic waiting time and a non-unit mass: the root is log 2.
example : discountedMass (Measure.dirac (1 : ℝ)) (fun _ => 2) id (log 2) = 1 := by
  simp [discountedMass, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]

-- Waiting time zero is excluded: discounting then leaves the entire mass unchanged.
example (r : ℝ) : discountedMass (Measure.dirac (0 : ℝ)) (fun _ => 2) id r = 2 := by
  simp [discountedMass]

-- A density can be constant until its cutoff: strict concavity does not require a strict slope.
example {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ (Ioi 0) (fun v : ℝ => ∫ a in Ioi 0,
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) a * exp (-(r * a) / v)) := by
  let ψ := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  have hi : Integrable ψ := (integrable_indicator_iff measurableSet_Ioc).mpr
    (continuous_const.integrableOn_Ioc (μ := volume))
  apply strictConcaveOn_speedLaplace (measurable_const.indicator measurableSet_Ioc) hi.integrableOn
  · intro a _
    simp only [Set.indicator]
    split <;> norm_num
  · rw [setIntegral_indicator measurableSet_Ioc]
    rw [inter_eq_right.mpr (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)]
    simp
  · intro a ha b hb hab
    by_cases h : b ≤ 1
    · simp [Set.indicator_of_mem (show a ∈ Ioc 0 1 from ⟨ha, hab.trans h⟩),
        Set.indicator_of_mem (show b ∈ Ioc 0 1 from ⟨hb, h⟩)]
    · rw [Set.indicator_of_notMem (show b ∉ Ioc 0 1 from fun bh => h bh.2)]
      by_cases h' : a ∈ Ioc 0 1 <;> simp [h']
  · exact hr
