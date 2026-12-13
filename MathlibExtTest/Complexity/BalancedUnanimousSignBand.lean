/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedUnanimousSignBand
import Mathlib.Tactic

-- Normalize the masses *separately at each panel size*, retaining the sign
-- of the unanimous outcome but no information on internally split panels.
example (x y : ℝ) (hx : 0<x) (hy : 0<y) (x1 : x<1) (y1 : y<1) :
    let pos := fun n : ℕ => y*((1-x)/2)^n+x*((1+y)/2)^n
    let neg := fun n : ℕ => y*((1+x)/2)^n+x*((1-y)/2)^n
    let mark := fun n => (pos n-neg n)/(pos n+neg n)
    mark 1=0 ∧ mark 3=x*y*(y-x)/(1+3*x*y) ∧
      mark 4=4*x*y*(y-x)/(1+6*x*y+x*y*((y-x)^2+x*y)) := by
  intro pos neg mark
  have plus n : 0<pos n+neg n := by
    dsimp only [pos,neg]; have a := sub_pos.mpr x1; have b := sub_pos.mpr y1; positivity
  have p3 : 0<1+3*x*y := by positivity
  have p4 : 0<1+6*x*y+x*y*((y-x)^2+x*y) := by positivity
  refine ⟨?_,?_,?_⟩
  · dsimp only [mark]; apply (div_eq_iff (plus _).ne').mpr; dsimp only [pos,neg]; ring
  · apply (div_eq_div_iff (plus 3).ne' p3.ne').mpr; dsimp only [pos,neg]; ring
  · apply (div_eq_div_iff (plus 4).ne' p4.ne').mpr; dsimp only [pos,neg]; ring
