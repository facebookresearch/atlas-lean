/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoDetectionAllocationJump
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count all six attempt tickets and both independent laboratory
-- activity bits. Test the jump against every possible integer split.
example :
    let count := fun (a b i : ℕ) => ∑ mask : Fin 64,∑ lab : Fin 4,
      let mass := ∏ j : Fin 6,(if mask.val.testBit j.val then a else b)
      let hits : ℕ := ∑ j : Fin 6,if mask.val.testBit j.val &&
        lab.val.testBit (if j.val < i then 0 else 1) then 1 else 0
      if hits ≥ 2 then mass else 0
    (∀ i : Fin 7,i≠0 → i≠6 → count 1 8 i.val<count 1 8 0) ∧
      (∀ i : Fin 7,i≠3 → count 8 1 i.val<count 8 1 3) := by
  intro count; constructor <;> intro i <;> fin_cases i <;> decide
