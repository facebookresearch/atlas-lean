/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismEpi

namespace Cslib.Modal.BoundedMorphism

private def loop : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ ↦ True, fun _ _ ↦ True⟩

-- Both worlds have an edge to false, and only false satisfies the atom.
private def pointed : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun _ y ↦ y = false, fun x _ ↦ x = false⟩

private def includeLoop : BoundedMorphism loop pointed where
  toFun := fun _ ↦ false
  atom_iff := fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  forth := fun _ ↦ rfl
  back := fun edge ↦ ⟨(), trivial, edge.symm⟩

-- The missing world has an edge into the image. Its two copies remain distinct.
example : ∃ (Z : Type) (T : KripkeModel Z Unit) (g h : BoundedMorphism pointed T),
    g.comp includeLoop = h.comp includeLoop ∧ g true ≠ h true := by
  apply exists_separatingPostcompositions includeLoop true
  rintro ⟨_, eq⟩
  change false = true at eq
  cases eq

private def duplicated : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun _ y ↦ y = false, fun _ _ ↦ True⟩

private def forget : BoundedMorphism duplicated loop where
  toFun := fun _ ↦ ()
  atom_iff := fun _ _ ↦ Iff.rfl
  forth := fun _ ↦ trivial
  back := fun {_x y} _ ↦ ⟨false, rfl, by cases y; rfl⟩

-- A surjective map can be cancelled even though it identifies two worlds.
example {Z : Type} {T : KripkeModel Z Unit} (g h : BoundedMorphism loop T)
    (same : g.comp forget = h.comp forget) : g = h :=
  (rightCancellable_iff_surjective forget).mpr (fun y ↦ ⟨false, by cases y; rfl⟩) g h same

end Cslib.Modal.BoundedMorphism
