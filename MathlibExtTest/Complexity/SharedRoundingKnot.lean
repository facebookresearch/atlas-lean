/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedRoundingKnot
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    let p := fun _ : Fin 2 => (1/2:ℝ)
    let x : Fin 2 → ℝ := ![1/8,3/8]; let y : Fin 2 → ℝ := ![5/8,7/8]
    let g := fun z : ℝ => z*(1-z)-(if z≤t then z*(t-z) else (z-t)*(1-z))
    (min (∑ i,p i*g (x i)) (∑ i,p i*g (y i))=1/8 ↔ t=1/2) := by
  intro p x y g
  have h := shared_rounding_knot p x p y (by intro i; norm_num [p]) (by intro i; norm_num [p])
    (by norm_num [p,Fin.sum_univ_succ])
    (by intro i; fin_cases i <;> constructor <;> norm_num [x])
    (by intro i; fin_cases i <;> constructor <;> norm_num [y])
    (by norm_num [p,x,Fin.sum_univ_succ]) (by norm_num [p,y,Fin.sum_univ_succ])
  have eq := (h.2 t ht).2.2
  change (_=_) ↔ _ at eq; constructor
  · intro z; exact (eq.mp (by convert z using 1; norm_num [p,x,y,Fin.sum_univ_succ])).1.trans
      (by norm_num [p,x,y,Fin.sum_univ_succ])
  · rintro rfl; have v := eq.mpr ⟨by norm_num [p,x,y,Fin.sum_univ_succ],
      by intro i; fin_cases i <;> norm_num [x],by intro i; fin_cases i <;> norm_num [y]⟩
    convert v using 1; norm_num [p,x,y,Fin.sum_univ_succ]
