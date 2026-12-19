/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TurningSlopeEdgeBin
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Start at zero with a fair direction. Enumerate the two turn coins,
-- not the edge-bin inverse formula. Different coins give the same
-- entire first-step profile but different second right-edge masses.
example :
    let dir := fun b : Bool => if b then (1:ℤ) else -1
    let go := fun (f : ℚ) (i j : Bool) => if i=j then 1-f else f
    let one := fun f (x : ℤ) => ∑ i,∑ j,if dir j=x then go f i j/2 else 0
    let two := fun f (x : ℤ) => ∑ i,∑ j,∑ k,if dir j+dir k=x then go f i j*go f j k/2 else 0
    (∀ x,one (1/4) x=one (2/3) x) ∧ two (1/4) 2≠two (2/3) 2 := by
  intro dir go one two; constructor
  · intro x; by_cases h : x=1 <;> by_cases l : x= -1 <;>
      norm_num [one,go,dir,Fintype.sum_bool,h,l,eq_comm]
  · norm_num [two,go,dir,Fintype.sum_bool]
