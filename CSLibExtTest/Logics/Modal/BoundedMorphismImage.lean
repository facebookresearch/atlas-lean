/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismImage

open Cslib.Modal

private def point : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩

private def two : KripkeModel Bool Unit := ⟨⟨false⟩, Eq, fun w _ => w = false⟩

private def intoFalse : BoundedMorphism point two where
  toFun _ := false
  atom_iff _ _ := ⟨fun _ => rfl, fun _ => trivial⟩
  forth _ := rfl
  back h := ⟨(), trivial, h⟩

-- This range is proper even though the inclusion into the target is a bounded morphism.
example : ¬ Function.Surjective intoFalse := by
  intro h
  obtain ⟨_, he⟩ := h true
  exact Bool.noConfusion he

example : intoFalse.imageInclusion.comp intoFalse.toImage = intoFalse :=
  intoFalse.imageInclusion_comp_toImage

-- The atom is globally true in the source and its image, but not in the whole target.
example : intoFalse.imageModel.Valid (.atom ()) :=
  (intoFalse.valid_iff_image (.atom ())).mp (fun _ => trivial)

example : ¬ two.Valid (.atom ()) := by
  intro h
  exact Bool.noConfusion (h true)
