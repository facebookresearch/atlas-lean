/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedFourBetaPeak
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ z∈Set.Ioo (4:ℝ) 5,
    let P := fun t : ℝ => 6*((1/10)*t)*((1/10)*t+1)*((9/10)*t)*((9/10)*t+1)/(t*(t+1)*(t+2)*(t+3))
    StrictMonoOn P (Set.Ioc 0 z) ∧ StrictAntiOn P (Set.Ici z) := by
  let D := fun t : ℝ => (6*(9/100)-1)*t^4+(22*(9/100)-2)*t^3+(18*(9/100)+5)*t^2+12*t+6
  have h := (balanced_four_beta_peak (1/10) (by norm_num)).2 (by norm_num)
  obtain ⟨z,pz,_,unique,up,down⟩ := h
  have pos : 0<D 4 := by norm_num [D]
  have neg : D 5<0 := by norm_num [D]
  have cont : Continuous D := by dsimp only [D]; fun_prop
  obtain ⟨w,hw,e⟩ := intermediate_value_Icc' (by norm_num : (4:ℝ)≤5) cont.continuousOn ⟨neg.le,pos.le⟩
  have order : 4<w ∧ w<5 := by constructor <;> apply lt_of_le_of_ne
                               · exact hw.1
                               · rintro rfl; exact pos.ne' e
                               · exact hw.2
                               · rintro rfl; exact neg.ne e
  have wz := (unique w (by linarith only [order.1])).mp (by convert e using 1; norm_num [D])
  refine ⟨z,wz ▸ order,?_⟩; convert And.intro up down using 1 <;> norm_num
