/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasureGallagerCriticalRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Set InformationTheory MathlibExt.InformationTheory.GallagerExponent
open scoped ENNReal

example :
    let W := erasureChannel (α := Bool) (ENNReal.ofReal (1 / 2)) (by norm_num)
    let u := PMF.uniformFintype Bool
    (∀ z ∈ Icc (0 : ℝ) 1, ∀ p : PMF Bool,
      gallagerE0 p W z - z * (Real.log 2 / 3) ≤ gallagerE0 u W 1 - Real.log 2 / 3) ∧
    (∃ z ∈ Icc (0 : ℝ) 1, ∃ p : PMF Bool,
      gallagerE0 u W 1 - Real.log 2 / 2 <
        gallagerE0 p W z - z * (Real.log 2 / 2)) := by
  classical
  let ε := ENNReal.ofReal (1 / 2)
  have he : ε ≤ 1 := by norm_num [ε]
  have hr : (1 - ε.toReal) * Real.log 2 / (1 + ε.toReal) = Real.log 2 / 3 := by
    rw [show ε.toReal = 1 / 2 by norm_num [ε]]
    ring
  have H := (erasure_gallager_critical_rate ε he).2
  constructor
  · exact (H (Real.log 2 / 3)).mpr hr.ge
  · have hn := mt (H (Real.log 2 / 2)).mp
        (show ¬ Real.log 2 / 2 ≤ (1 - ε.toReal) * Real.log 2 / (1 + ε.toReal) by
          rw [hr]
          linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    push Not at hn
    exact hn

/-! At `e = 1/4`: the fair-input value at `ρ = 1` is `-log(5/8)`, endpoint attainment holds at
`R = (3/5) log 2` and fails at `R = (2/3) log 2`, which is still below the capacity
`(3/4) log 2`. -/
example :
    let W := erasureChannel (α := Bool) (ENNReal.ofReal (1 / 4)) (by norm_num)
    let u := PMF.uniformFintype Bool
    gallagerE0 u W 1 = -Real.log (5 / 8) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, ∀ p : PMF Bool,
      gallagerE0 p W z - z * (3 / 5 * Real.log 2) ≤ gallagerE0 u W 1 - 3 / 5 * Real.log 2) ∧
    (∃ z ∈ Icc (0 : ℝ) 1, ∃ p : PMF Bool,
      gallagerE0 u W 1 - 2 / 3 * Real.log 2 <
        gallagerE0 p W z - z * (2 / 3 * Real.log 2)) ∧
    2 / 3 * Real.log 2 < 3 / 4 * Real.log 2 := by
  classical
  let ε := ENNReal.ofReal (1 / 4)
  have he : ε ≤ 1 := by norm_num [ε]
  have hε : ε.toReal = 1 / 4 := by norm_num [ε]
  have hr : (1 - ε.toReal) * Real.log 2 / (1 + ε.toReal) = 3 / 5 * Real.log 2 := by
    rw [hε]
    ring
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have H := erasure_gallager_critical_rate ε he
  refine ⟨?_, (H.2 _).mpr hr.ge, ?_, by linarith⟩
  · rw [((H.1 1 zero_le_one).2), hε]
    beta_reduce
    rw [one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · have hn := mt (H.2 (2 / 3 * Real.log 2)).mp
        (show ¬ 2 / 3 * Real.log 2 ≤ (1 - ε.toReal) * Real.log 2 / (1 + ε.toReal) by
          rw [hr]
          linarith)
    push Not at hn
    exact hn
