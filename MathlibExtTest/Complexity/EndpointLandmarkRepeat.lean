/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EndpointLandmarkRepeat
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example :
    let h := (![13/40,11/40,9/40,7/40] : Fin 4 → ℝ)
    let s := fun i => (h i+h (Fin.rev i))/2; let d := fun i => (h i-h (Fin.rev i))/2
    let e := 3/10-(∑ i,(s i)^2); let k := sqrt ((∑ i,(d i)^2)/e)
    (1+k)/2=3/4 ∧ (fun i => s i+d i/k)=(![2/5,3/10,1/5,1/10] : Fin 4 → ℝ) := by
  intro h s d e k; have se : e=1/20 := by norm_num [e,s,h,Fin.sum_univ_succ,Fin.rev]
  have energy : (∑ i,(d i)^2)=1/80 := by norm_num [d,h,Fin.sum_univ_succ,Fin.rev]
  have gain : k=1/2 := by dsimp only [k]; rw [energy,se]; norm_num
  rw [gain]; constructor; · norm_num
  funext i; fin_cases i <;> norm_num [s,d,h,Fin.rev]
