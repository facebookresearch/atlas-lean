/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DoseScaledOddRepairAudit
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate all sign words with relative error odds 1:2:1:2, using
-- integer odds tickets. The two original mechanisms are interior.
-- At a doubled dose the first probe is blind but the second separates.
example :
    let a : Fin 4 → ℤ := ![1,2,1,2]
    let scale := fun (n d : ℤ) => ∏ i : Fin 4,(d+n*a i)
    let change := fun (n d f g : ℤ) (i : ℕ) => ∑ w : Fin 16,
      let bit := fun j : Fin 4 => w.val.testBit j.val
      let cnt := ∑ j : Fin 4,if bit j then 1 else (0:ℕ)
      (∏ j : Fin 4,(if bit j then n*a j else d))*(if cnt=1 then f else if cnt=3 then g else 0)*
        (if w.val.testBit i then -1 else 1)
    let same := fun n i => change n 1 4 1 i*scale n 2=change n 2 2 2 i*scale n 1
    same 1 0 ∧ same 1 1 ∧ same 2 0 ∧ ¬same 2 1 := by decide
