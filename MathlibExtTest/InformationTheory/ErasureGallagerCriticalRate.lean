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
