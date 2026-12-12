/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedRaceAgreement
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory Real

example :
    let p : Fin 3 → ℝ := ![1/6,1/3,1/2]; let q := fun _ : Fin 3 => (1/3:ℝ)
    (∫ t : ℝ in Set.Ioi 0, ∏ j,exp (-(max (p j/p 1) (q j/q 1))*t))=2/7 := by
  intro p q
  have z := (shared_race_agreement p q (by intro i; fin_cases i <;> norm_num [p])
    (by simp [q]) (by norm_num [p,Fin.sum_univ_succ]) (by norm_num [q,Fin.sum_univ_succ])).1 1
  convert z.1 using 1; norm_num [p,q,Fin.sum_univ_succ]
