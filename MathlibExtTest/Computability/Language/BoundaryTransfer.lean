/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Computability.Language.BoundaryTransfer

/-! # Unique and ambiguous cuts even when the empty word is permitted -/

namespace BoundaryTransferTest

private def withLetter (a : Bool) : Set (List Bool) := {[], [a]}

private theorem finiteWithLetter (a : Bool) : (withLetter a).Finite :=
  (Set.finite_singleton [a]).insert []

private theorem candidate (a : Bool) (u : List Bool) {x : List Bool}
    (hx : x ∈ withLetter a) (hxu : x ++ u ∈ withLetter a) : u = [] ∨ u = [a] := by
  change x = [] ∨ x = [a] at hx
  change x ++ u = [] ∨ x ++ u = [a] at hxu
  rcases hx with rfl | rfl
  · simpa using hxu
  · exact Or.inl (by simpa using hxu)

-- The left set is not prefix-free and the right set is not suffix-free, but their
-- respective nonempty extensions are different, so every split is unique.
example : (Set.image2 List.append (withLetter false) (withLetter true)).ncard =
    (withLetter false).ncard * (withLetter true).ncard := by
  apply (Language.ncard_mul_eq_iff_no_boundaryTransfer _ _
    (finiteWithLetter _) (finiteWithLetter _)).2.mpr
  intro u h
  obtain ⟨⟨x, hx, hxu⟩, y, hy, huy⟩ := h
  rcases candidate false u hx hxu with h | rfl
  · exact h
  · change false :: y = [] ∨ false :: y = [true] at huy
    simp at huy

-- A one-letter overlap gives two distinct splittings of the same one-letter word.
example : (Set.image2 List.append (withLetter false) (withLetter false)).ncard <
    (withLetter false).ncard * (withLetter false).ncard := by
  obtain ⟨le, eq⟩ := Language.ncard_mul_eq_iff_no_boundaryTransfer _ _
    (finiteWithLetter false) (finiteWithLetter false)
  refine lt_of_le_of_ne le (fun he => ?_)
  have h : Language.BoundaryTransfer (withLetter false) (withLetter false) [false] :=
    ⟨⟨[], Or.inl rfl, Or.inr rfl⟩, [], Or.inl rfl, Or.inr rfl⟩
  exact List.cons_ne_nil _ _ (eq.mp he [false] h)

-- With no left factor there can be no overlap, even for an unrestricted right language.
example (B : Set (List Bool)) : Set.InjOn (Function.uncurry List.append) (∅ ×ˢ B) := by
  apply (Language.injOn_append_iff_no_boundaryTransfer ∅ B).mpr
  rintro u ⟨⟨_, hx, _⟩, _⟩
  exact hx.elim

end BoundaryTransferTest
