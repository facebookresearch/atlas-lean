/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdjacentAlarmProductInterval
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count each of the eight complete three-edge alarm traces on four
-- draws, including failures on eligible edges. The two sources and
-- their true pair frequencies differ; exposing one direction suffices.
example :
    let count := fun (left a b : ℕ) (pat : Fin 8) => ∑ word : Fin 16,
      let bit := fun i => word.val.testBit i
      let wt := fun i => if bit i then left else 4-left
      let edge := fun i => if bit i=bit (i+1) then 0 else if bit i then a else b
      (∏ i ∈ range 4,wt i)*(∏ i ∈ range 3,if pat.val.testBit i then edge i else 6-edge i)
    (∀ pat,count 2 3 3 pat=count 1 2 6 pat) ∧ 2*2*3≠1*3*2 := by
  intro count; constructor
  · intro pat; fin_cases pat <;> decide
  · decide
