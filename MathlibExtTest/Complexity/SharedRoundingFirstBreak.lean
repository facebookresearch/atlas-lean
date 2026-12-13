/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedRoundingFirstBreak
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate two independent ticket draws and all independent or shared
-- rounding decisions. At thresholds below two, zero denotes an unknown
-- origin mass: two different laws and different rounding mechanisms can
-- give the same single and maximum bins. At two the decks separate.
example :
    let law := fun (p : ℚ) (b : Bool) => if b then p else 1-p
    let pass := fun (i j : Bool) (k u : ℕ) => (if i then 0 else 5)+(if j then k else 0)≤u
    let raw := fun (p w r : ℚ) (k u : ℕ) =>
      let s := ∑ i,∑ j,if pass i j k u then law p i*law w j else 0
      let joint := ∑ i,∑ l,∑ j,if pass i j k u ∧ pass l j k u then law p i*law p l*law w j else 0
      (s,r*joint+(1-r)*s^2)
    (∀ u : Fin 2,raw (1/2) (1/2) (1/2) 2 u.val=raw (3/8) (1/3) 1 3 u.val) ∧
      raw (1/2) (1/2) (1/2) 2 2≠raw (3/8) (1/3) 1 3 2 := by
  intro law pass raw; constructor
  · intro u; fin_cases u <;> norm_num [raw,pass,law,Fintype.sum_bool]
  · norm_num [raw,pass,law,Fintype.sum_bool]
