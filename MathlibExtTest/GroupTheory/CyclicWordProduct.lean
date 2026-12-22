/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicWordProduct

private def exampleWord : List (Equiv.Perm (Fin 3)) := [Equiv.swap 1 2, Equiv.swap 0 1]

-- Rotating three positions is rotating once, and the product need not stay equal.
example : (exampleWord.rotate 3).prod ≠ exampleWord.prod := by
  intro eq
  have value := congrArg (fun e : Equiv.Perm (Fin 3) ↦ e 0) eq
  change (1 : Fin 3) = 2 at value
  exact (by decide : (1 : Fin 3) ≠ 2) value

example : orderOf (exampleWord.rotate 3).prod = orderOf exampleWord.prod :=
  List.orderOf_prod_rotate exampleWord 3

-- The two products are different three-cycles.
example : (exampleWord.rotate 3).prod ^ 3 = 1 := by
  apply (List.prod_rotate_pow_eq_one_iff exampleWord 3 3).mpr
  apply Equiv.ext
  intro i
  exact (show ∀ j : Fin 3, (exampleWord.prod ^ 3) j = j by decide) i

example (k : ℕ) : orderOf (([] : List (Equiv.Perm (Fin 3))).rotate k).prod = 1 := by
  rw [List.orderOf_prod_rotate]
  simp
