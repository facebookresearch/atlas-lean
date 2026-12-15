/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismEqualizer

namespace Cslib.Modal.BoundedMorphism

private inductive World where
  | root | leftLeaf | rightLeaf | idle

private def fork : KripkeModel World Bool :=
  ⟨⟨.root⟩, fun x y ↦ x = .root ∧ (y = .leftLeaf ∨ y = .rightLeaf), fun _ _ ↦ False⟩

private def swapLeaves : World → World
  | .root => .root
  | .leftLeaf => .rightLeaf
  | .rightLeaf => .leftLeaf
  | .idle => .idle

private theorem swapLeaves_involutive (x : World) : swapLeaves (swapLeaves x) = x := by
  cases x <;> rfl

private theorem swapLeaves_forth {x y : World} (h : fork.rel x y) :
    fork.rel (swapLeaves x) (swapLeaves y) := by
  obtain ⟨rfl, rfl | rfl⟩ := h
  · exact ⟨rfl, Or.inr rfl⟩
  · exact ⟨rfl, Or.inl rfl⟩

private def swapMorph : BoundedMorphism fork fork where
  toFun := swapLeaves
  atom_iff _ _ := Iff.rfl
  forth := swapLeaves_forth
  back := by
    intro x next edge
    have h := swapLeaves_forth edge
    rw [swapLeaves_involutive] at h
    exact ⟨swapLeaves next, h, swapLeaves_involutive next⟩

-- The maps agree at the root, but disagree at its reachable leaves.
example : id fork World.root = swapMorph World.root := rfl

example : ¬ (id fork).stableAgreement swapMorph World.root := by
  intro h
  have edge : fork.rel World.root World.leftLeaf := ⟨rfl, Or.inl rfl⟩
  have equal : World.leftLeaf = World.rightLeaf := h _ (.single edge)
  cases equal

private def singletonModel : KripkeModel Unit Bool :=
  ⟨⟨()⟩, fun _ _ ↦ False, fun _ _ ↦ False⟩

private def toIdle : BoundedMorphism singletonModel fork where
  toFun _ := .idle
  atom_iff _ _ := Iff.rfl
  forth := False.elim
  back := by
    intro _ _ edge
    have h : World.idle = World.root := edge.1
    cases h

-- A map to the isolated agreement world factors through the equalizer uniquely.
example : ∃ hne : Nonempty {x : World // (id fork).stableAgreement swapMorph x},
    ∃ lift : BoundedMorphism singletonModel ((id fork).equalizerModel swapMorph hne),
      ((id fork).equalizerInclusion swapMorph hne).comp lift = toIdle ∧
      ∀ other : BoundedMorphism singletonModel ((id fork).equalizerModel swapMorph hne),
        ((id fork).equalizerInclusion swapMorph hne).comp other = toIdle → other = lift := by
  have eq : (id fork).comp toIdle = swapMorph.comp toIdle :=
    BoundedMorphism.ext _ _ fun _ ↦ rfl
  let hne := (id fork).equalizerWorld_nonempty_of_equalizes swapMorph toIdle eq
  exact ⟨hne, (id fork).existsUnique_factorThroughEqualizer swapMorph hne toIdle eq⟩

end Cslib.Modal.BoundedMorphism
