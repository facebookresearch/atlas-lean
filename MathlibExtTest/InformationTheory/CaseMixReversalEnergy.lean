/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CaseMixReversalEnergy
import Mathlib.Tactic

open Finset InformationTheory

-- On two equally common strata with effects both equal to one, a reversal
-- cannot occur unless the two squared relative shifts sum to at least two.
example (d : Fin 2 → ℝ) (bal : d 0+d 1=0) (rev : 1+(d 0+5*d 1)/4≤0) :
    2≤d 0^2+d 1^2 := by
  let w : Fin 2 → ℝ := fun _ => 1/2
  let y : Fin 2 → ℝ := ![1,3]; let z : Fin 2 → ℝ := ![0,2]
  have h := case_mix_reversal_energy w y z (1/2) (fun _ => by norm_num [w])
    (by norm_num [w,Fin.sum_univ_two]) (by norm_num [w,y,z,Fin.sum_univ_two])
    (by norm_num [w,y,z,Fin.sum_univ_two])
  have b := (h.2.2.2.1 d (by norm_num [w,Fin.sum_univ_two]; linarith only [bal])
    (by norm_num [w,y,z,Fin.sum_univ_two]; linarith only [rev])).1
  norm_num [w,y,z,Fin.sum_univ_two] at b
  linarith only [b]
