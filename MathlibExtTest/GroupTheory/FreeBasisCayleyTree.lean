/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeBasisCayleyTree
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # Tests for the Cayley graph of a free group basis -/

namespace FreeBasisCayleyTreeTest

open FreeGroup SimpleGraph

private abbrev x : FreeGroup Bool := FreeGroup.of false
private abbrev y : FreeGroup Bool := FreeGroup.of true
private abbrev G : SimpleGraph (FreeGroup Bool) :=
  mulCayley (Set.range (FreeGroupBasis.ofFreeGroup Bool))

example : G.IsTree := (FreeGroupBasis.ofFreeGroup Bool).isTree_mulCayley

-- An edge multiplies on the right by one generator, not on the left.
example : G.Adj x (x * y) := by
  apply (mulCayley_adj' _ _ _).2
  refine ⟨?_, y, ⟨true, rfl⟩, Or.inl rfl⟩
  exact fun h ↦ FreeGroup.of_ne_one true (mul_left_cancel ((mul_one x).trans h)).symm

example : ¬ G.Adj x (y * x) := by
  intro h
  obtain ⟨_, _, ⟨i, rfl⟩, hleft | hright⟩ := (mulCayley_adj' _ _ _).1 h
  · cases i
    · exact (by decide : (x * x : FreeGroup Bool) ≠ y * x) hleft
    · exact (by decide : (x * y : FreeGroup Bool) ≠ y * x) hleft
  · cases i
    · exact (by decide : (x : FreeGroup Bool) ≠ y * x * x) hright
    · exact (by decide : (x : FreeGroup Bool) ≠ y * x * y) hright

-- The empty free basis still gives a nonempty graph, with one vertex and no edges.
example : (⊥ : SimpleGraph (FreeGroup Empty)).IsTree := by
  have empty : Set.range (FreeGroupBasis.ofFreeGroup Empty) = ∅ := by
    ext g
    constructor
    · rintro ⟨i, _⟩
      exact i.elim
    · simp
  simpa only [empty, mulCayley_empty] using (FreeGroupBasis.ofFreeGroup Empty).isTree_mulCayley

end FreeBasisCayleyTreeTest
