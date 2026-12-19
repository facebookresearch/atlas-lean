/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismMono

namespace Cslib.Modal.BoundedMorphism

private def loop : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ ↦ True, fun _ _ ↦ True⟩

private def toggle : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun x y ↦ y = (!x), fun _ _ ↦ True⟩

private def collapse : BoundedMorphism toggle loop where
  toFun := fun _ ↦ ()
  atom_iff := fun _ _ ↦ Iff.rfl
  forth := fun _ ↦ trivial
  back := fun {x y} _ ↦ ⟨!x, rfl, by cases y; rfl⟩

-- The witness can exhibit the prescribed ordered pair of distinct worlds.
example : ∃ (Z : Type) (S : KripkeModel Z Unit) (g h : BoundedMorphism S toggle) (z : Z),
    collapse.comp g = collapse.comp h ∧ g z = false ∧ h z = true ∧ g z ≠ h z :=
  exists_separatingPrecompositions collapse (x := false) (y := true) rfl (by decide)

private def pointed : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun _ y ↦ y = false, fun _ _ ↦ True⟩

private def includeLoop : BoundedMorphism loop pointed where
  toFun := fun _ ↦ false
  atom_iff := fun _ _ ↦ Iff.rfl
  forth := fun _ ↦ rfl
  back := fun edge ↦ ⟨(), trivial, edge.symm⟩

-- The inclusion misses true, but is left-cancellable because it is injective.
example {Z : Type} {S : KripkeModel Z Unit} (g h : BoundedMorphism S loop)
    (same : includeLoop.comp g = includeLoop.comp h) : g = h :=
  (leftCancellable_iff_injective includeLoop).mpr (fun _ _ _ ↦ Subsingleton.elim _ _) g h same

end Cslib.Modal.BoundedMorphism
