/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BoundedDelayAffineClockFit
import Mathlib.Tactic

open Finset InformationTheory

-- For send times (0,1,3) and stamps (0,2,3), unit delay is attained, and
-- the slope intervals from the two successive pairs certify its necessity.
example : let t : Fin 3 → ℝ := ![0,1,3]; let y : Fin 3 → ℝ := ![0,2,3]
    IsLeast {d : ℝ | ∃ a b : ℝ, ∀ i,y i-(a+b*t i)∈Set.Icc 0 d} 1 := by
  intro t y
  have inj : Function.Injective t := by
    intro i j e; fin_cases i <;> fin_cases j <;> norm_num [t] at *
  have h := (bounded_delay_affine_clock_fit t y inj 0 1 (by norm_num [t])).1
  refine ⟨⟨0,1,by intro i; fin_cases i <;> norm_num [t,y]⟩,?_⟩
  intro d fit
  have lower := (h d).mp fit (0,1) (by norm_num [t]) (1,2) (by norm_num [t])
  norm_num [t,y] at lower; exact lower
