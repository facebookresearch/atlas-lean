/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.ErdosProblem1063MonierBound

open scoped Nat
open MathlibExt.NumberTheory.ErdosProblem1063Wanted

-- At the first admissible k, 3! = 6 meets the size condition, and 6 is the only
-- factor that does not divide 20 = 6.choose 3.
example : 2 * 3 ≤ 3 ! ∧ (3 !).choose 3 = 20 ∧
    (∀ i < 3, ¬ (((3 !) - i) ∣ (3 !).choose 3) ↔ i = 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

example : monierBound := monierBound_holds
