/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedDitherActiveCut
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open InformationTheory Set

-- A triangle need not prevent improvement: with rates .1, .2, .3 only edge 1--2 is tight.
example : let p : Fin 3 → ℝ := ![1/10,1/5,3/10]; let r : Fin 3 → Fin 3 := ![1,2,0]
    let c : Fin 3 → Bool := ![false,false,true]; let w := fun i => min (p i) (p (r i))
    let h := fun i => max (p i) (p (r i))
    ∃ x∈Ioc (0:ℝ) (1/2),∀ i,|w i*((if c i=c (r i) then 1/2+x else 1/2-x)-h i)|<1/25 := by
  intro p r c w h
  have top : IsGreatest (Set.range (fun i => w i*(1/2-h i))) (1/25) := by
    constructor
    · exact ⟨1,by norm_num [p,r,w,h]⟩
    · rintro _ ⟨i,rfl⟩; fin_cases i <;> norm_num [p,r,w,h]
  apply ((shared_dither_active_cut id r p (by intro i; fin_cases i <;> norm_num [p])
    (1/25) top c).1).mp
  intro i; fin_cases i <;> norm_num [p,r,c,id]
