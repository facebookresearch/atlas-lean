/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveSitePacketCutRatios
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate each cut and both block signs. The 15/13 sign-pair
-- ticket weights give positive correlation 1/14. Scale gains by 20.
-- Reversing the unequal end-gap weights and gains fixes all 16 readings.
example :
    let measure := fun (w : Fin 3 → ℤ) (g : Fin 4 → ℤ) (mask : ℕ) => ∑ k,∑ a : Bool,∑ b : Bool,
      (if a=b then 15 else 13)*w k*∏ i : Fin 4,if mask.testBit i.val then
        (if (if i.val≤k.val then a else b) then g i else -g i) else 1
    ∀ s : Fin 16,measure ![35,81,14] ![15,8,10,10] s.val=
      measure ![14,81,35] ![10,10,8,15] s.val := by
  intro measure s; fin_cases s <;> decide
