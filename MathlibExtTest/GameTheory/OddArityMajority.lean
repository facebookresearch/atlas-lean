/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.OddArityMajority
import Mathlib.Tactic

open MathlibExt.GameTheory.OddArityMajority

namespace MathlibExtTest.GameTheory.OddArityMajority

-- With five children, two top subtrees are all positive, and one other has two positive leaves.
-- A flip inside that third subtree can matter, while the same local flip elsewhere does not.
private def marks (w : Address 2 2) : Bool :=
  decide (w 0 = 2 ∨ w 0 = 4 ∨ (w 0 = 1 ∧ w 1 < 2))
private def swing : Address 2 2 := ![1, 3]
private def idle : Address 2 2 := ![0, 3]

example : outcome 2 2 marks = false ∧ outcome 2 2 (Function.update marks swing true) = true ∧
    outcome 2 2 (Function.update marks idle true) = false := by decide +kernel

private noncomputable def influence (r h : ℕ) (w : Address r h) : ℚ :=
  (Fintype.card {x : Address r h → Bool // outcome r h (Function.update x w (!x w)) ≠
    outcome r h x} : ℚ) / Fintype.card (Address r h → Bool)

-- Enumerate the five-bit masks directly, testing the actual outcomes on both assignments.
example : (List.range 32).countP (fun m =>
    let x := fun a : Address 2 1 => m.testBit (a 0).val
    outcome 2 1 (fun a => if a 0 = 4 then !x a else x a) != outcome 2 1 x) = 12 := by
  decide +kernel

example : influence 2 2 swing = 9 / 64 := by
  unfold influence; rw [leaf_influence]; norm_num [Nat.choose]

example (a : Address 3 3) : influence 3 3 a = 125 / 4096 := by
  unfold influence; rw [leaf_influence]; norm_num [Nat.choose]

example (h : ℕ) (a : Address 0 h) : influence 0 h a = 1 := by
  unfold influence; rw [leaf_influence]; simp

example (r : ℕ) (a : Address r 0) : influence r 0 a = 1 := by
  unfold influence; rw [leaf_influence]; simp

#print axioms MathlibExt.GameTheory.OddArityMajority.leaf_influence

end MathlibExtTest.GameTheory.OddArityMajority
