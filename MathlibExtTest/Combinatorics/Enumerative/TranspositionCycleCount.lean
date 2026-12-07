/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount

namespace MathlibExtTest.Combinatorics.Enumerative.TranspositionCycleCount

open Equiv Equiv.Perm MetaMathlibExt

-- The identity of `Fin 3` has three cycles; a transposition joins two of them.
example : cycleQuotientCount (1 : Perm (Fin 3)) = 3 := cycleQuotientCount_one

example : cycleQuotientCount (swap (0 : Fin 3) 1) = 2 := by
  have h := cycleQuotientCount_swap_mul_of_not_sameCycle (σ := (1 : Perm (Fin 3))) (x := 0) (y := 1)
    (by decide)
  rw [mul_one, cycleQuotientCount_one, Fintype.card_fin] at h
  omega

-- Multiplying `(0 1 2)` by `swap 0 1` splits it, and `0` and `1` no longer share a cycle.
example : ¬ (swap (0 : Fin 3) 1 * List.formPerm [0, 1, 2]).SameCycle 0 1 :=
  fun h => (sameCycle_swap_mul_iff (x := (0 : Fin 3)) (y := 1) (by decide)).1 h (by decide)

example : cycleQuotientCount (swap (0 : Fin 3) 1 * List.formPerm [0, 1, 2]) =
    cycleQuotientCount (List.formPerm [(0 : Fin 3), 1, 2]) + 1 :=
  cycleQuotientCount_swap_mul_of_sameCycle (by decide) (by decide)

-- The cycles of a transposition.
example : (swap (0 : Fin 4) 2).SameCycle 2 0 ∧ ¬ (swap (0 : Fin 4) 2).SameCycle 1 3 :=
  ⟨sameCycle_swap_iff.2 (by simp), fun h => by simpa using sameCycle_swap_iff.1 h⟩

-- The transposition lower bound: the 3-cycle `(0 1 2)`, a product of two transpositions, has one
-- cycle, and `3 - 1 ≤ 2`.
example : Fintype.card (Fin 3) - cycleQuotientCount ([swap (0 : Fin 3) 1, swap 1 2].prod) ≤ 2 :=
  card_sub_cycleQuotientCount_le_length (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨0, 1, by decide, rfl⟩, ⟨1, 2, by decide, rfl⟩⟩)

end MathlibExtTest.Combinatorics.Enumerative.TranspositionCycleCount
