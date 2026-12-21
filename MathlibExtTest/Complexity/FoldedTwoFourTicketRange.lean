/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FoldedTwoFourTicketRange
import Mathlib.Tactic

-- Enumerate all 2^k assignments, keeping each one's integer ticket weight.
-- The 3:1 side odds apply to both panel sizes; neither orientation survives.
example :
    let grow := fun (xs : List (ℤ × ℕ)) => xs.flatMap fun v =>
      [(v.1+1,3*v.2),(v.1-1,v.2)]
    let a := grow (grow [(0,1)]); let b := grow (grow a)
    let mass : List (ℤ × ℕ) → ℕ → ℕ := fun xs k =>
      (xs.map fun v => if v.1.natAbs=k then v.2 else 0).sum
    (2*(mass a 2 : ℚ)/16+3*(mass b 2 : ℚ)/256)/5=17/32 ∧
      (2*(mass a 4 : ℚ)/16+3*(mass b 4 : ℚ)/256)/5=123/640 := by
  intro grow a b mass
  have e : mass a 2=10 ∧ mass b 2=120 ∧ mass a 4=0 ∧ mass b 4=82 := by decide
  rw [e.1,e.2.1,e.2.2.1,e.2.2.2]; norm_num
