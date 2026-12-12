/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CensoredRaceInformation
import Mathlib.Tactic

open Finset Real MeasureTheory InformationTheory

-- The slopes 3 and -1 cancel at weights 1/4 and 3/4. The winner-only information
-- therefore equals the information with the event time recorded.
example : let w : Fin 2 → ℝ := ![1/4,3/4]
    let u : Fin 2 → ℝ := ![3,-1]
    let m := ∑ i,w i*u i
    let none := fun t : ℝ => exp (-1*(1+t*m))
    let win := fun i (t : ℝ) => (1-none t)*(w i*(1+t*u i))/(1+t*m)
    let J := (deriv none 0)^2/none 0+∑ i,(deriv (win i) 0)^2/(win i 0)
    J=(1-exp (-1))*3 := by
  intro w u m none win J
  have h := censored_race_information w u 1 (by norm_num)
    (by intro i; fin_cases i <;> norm_num [w]) (by norm_num [w,Fin.sum_univ_two])
  have mean : m=0 := by norm_num [m,w,u,Fin.sum_univ_two]
  have equal := h.2.2 mean
  change _=J at equal; rw [←equal,h.2.1]; norm_num [w,u,Fin.sum_univ_two]
