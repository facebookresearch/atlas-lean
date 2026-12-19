/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismModalOperators

namespace Cslib.Modal.BoundedMorphism

private def arrows : KripkeModel Bool Unit := ⟨⟨false⟩, fun _ y ↦ y = true, fun _ _ ↦ False⟩
private def dead : KripkeModel Bool Unit := ⟨⟨false⟩, fun _ _ ↦ False, fun _ _ ↦ False⟩

-- A map from a dead frame preserves the forward inclusion but need not lift edges.
example : (∀ s : Set Bool, dead.successorDiamond s ⊆ arrows.successorDiamond s) ∧
    ¬ (∀ s : Set Bool, arrows.successorDiamond s ⊆ dead.successorDiamond s) := by
  constructor
  · exact fun _ _ ⟨_, edge, _⟩ ↦ edge.elim
  · intro h
    have noSucc : false ∈ dead.successorDiamond {true} :=
      h {true} ⟨true, rfl, rfl⟩
    obtain ⟨_, edge, _⟩ := noSucc
    exact edge

-- Swapping the frames gives back without forth, again with identity as the world map.
example : (∀ s : Set Bool, dead.successorDiamond s ⊆ arrows.successorDiamond s) ∧
    ¬ ∃ g : BoundedMorphism arrows dead, g.toFun = _root_.id := by
  refine ⟨fun _ _ ⟨_, edge, _⟩ ↦ edge.elim, ?_⟩
  rintro ⟨g, _⟩
  exact g.forth (show arrows.rel false true from rfl)

-- A noninjective map can pass the singleton tests and hence be bounded.
private def one : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ ↦ True, fun _ _ ↦ False⟩

example : ∃ g : BoundedMorphism arrows one, g.toFun = fun _ ↦ () := by
  apply (exists_boundedMorphism_iff_diamond_singletons (M := arrows) (N := one)
    (fun _ ↦ ()) (fun _ _ ↦ Iff.rfl)).mpr
  intro v
  cases v
  ext x
  exact ⟨fun _ ↦ ⟨(), trivial, rfl⟩, fun _ ↦ ⟨true, rfl, rfl⟩⟩

end Cslib.Modal.BoundedMorphism
