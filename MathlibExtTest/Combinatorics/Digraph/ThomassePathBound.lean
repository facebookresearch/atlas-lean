/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.ThomassePathBound

/-! Regression tests for directed cycle, girth, and path indexing. -/

open MathlibExt.GraphTheory.ThomassePathConjectureAIMCombinatoricsProblem204Wanted

private def digon : Digraph (Fin 2) where
  Adj u v := u ≠ v

-- The cycle wraps from vertex 1 back to vertex 0. A one-vertex cycle would require a loop.
example : HasGirth digon 2 := by
  refine ⟨by decide, ⟨id, Function.injective_id, ?_⟩, ?_⟩
  · change ∀ i : Fin 2, i ≠ i + 1
    decide
  · intro m hm hc
    have h : m = 0 := by omega
    subst m
    obtain ⟨c, _, step⟩ := hc
    exact (step 0) (congrArg c (by decide))

example : HasDirPath digon 1 := by
  refine ⟨id, Function.injective_id, ?_⟩
  change ∀ i : Fin 1, i.castSucc ≠ i.succ
  decide

-- The same graph cannot support an injective path with three vertices.
example : ¬ HasDirPath digon 2 := by
  rintro ⟨p, hp, _⟩
  have h := Fintype.card_le_of_injective p hp
  simp at h

-- The first even and odd girths covered by the theorem.
example : ¬ ThomasseBoundForGirth 4 :=
  fun h => thomassePathBoundForSomeGirthAtLeastFour_refuted ⟨4, by decide, h⟩

example : ¬ ThomasseBoundForGirth 5 :=
  fun h => thomassePathBoundForSomeGirthAtLeastFour_refuted ⟨5, by decide, h⟩
