/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AlternatingBridgeGapDesign
import Mathlib.Tactic

open InformationTheory Real MeasureTheory Finset

-- On a three-cycle the gaps 1, 2, 3 force strictly larger risk than uniform gaps of two.
example : let J := fun u : ℝ => ∫ z in (0:ℝ)..u,(exp z-1)*(exp (u-z)-1)/(exp u-1)
    J 4 < (J 3+J 5+J 4)/3 := by
  intro J; let d : Fin 3 → ℝ := ![1,2,3]; let σ := Equiv.addRight (1 : Fin 3)
  have h := alternating_bridge_gap_design σ d (by intro i; fin_cases i <;> norm_num [d])
  change J (2*((Fintype.card (Fin 3):ℝ)⁻¹*∑ i,d i))≤_ ∧ _ at h
  have le := h.1
  have ne := h.2.not.mpr (by
    intro e; have t := e 0; norm_num [σ,d,Fin.sum_univ_succ,Equiv.addRight] at t)
  have lt := lt_of_le_of_ne le (Ne.symm ne)
  convert lt using 1 <;> norm_num [J,σ,d,Fin.sum_univ_succ]; ring
