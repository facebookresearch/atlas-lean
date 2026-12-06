/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# Mixing two pushout witnesses changes the descended map

Two presentations of the same pushout of Boolean types recover the same original
comparison legs. Each presentation gives its own scalar descent. Using the whole
map from one with the scalar leg of the other gives distinct values on `inr false`.
Transporting the cocone along the coordinate change instead preserves the descent.
-/

set_option autoImplicit false

open CategoryTheory Limits

namespace StockMixedWitnessDescent

noncomputable section

private abbrev Bits := Sum Bool Bool

private def inclusion : (Bool : Type) ⟶ Bits := TypeCat.ofHom Sum.inl

private def sourceFlip : (Bool : Type) ⟶ Bool := TypeCat.ofHom Bool.not

private def targetFlip : (Bits : Type) ⟶ Bits := TypeCat.ofHom (Sum.map Bool.not Bool.not)

private theorem sourceFlip_cancel : sourceFlip ≫ sourceFlip = 𝟙 (Bool : Type) := by
  apply ConcreteCategory.hom_ext
  intro value
  cases value <;> rfl

private theorem targetFlip_cancel : targetFlip ≫ targetFlip = 𝟙 (Bits : Type) := by
  apply ConcreteCategory.hom_ext
  intro value
  cases value with
  | inl bit => cases bit <;> rfl
  | inr bit => cases bit <;> rfl

private def sourceFlipIso : (Bool : Type) ≅ Bool :=
  ⟨sourceFlip, sourceFlip, sourceFlip_cancel, sourceFlip_cancel⟩

private def targetFlipIso : (Bits : Type) ≅ Bits :=
  ⟨targetFlip, targetFlip, targetFlip_cancel, targetFlip_cancel⟩

private theorem original : IsPushout (𝟙 (Bool : Type)) inclusion inclusion (𝟙 (Bits : Type)) :=
  IsPushout.of_id_fst

private theorem flipped : IsPushout sourceFlip inclusion inclusion targetFlip := by
  let _ : IsIso sourceFlip := by
    change IsIso sourceFlipIso.hom
    infer_instance
  let _ : IsIso targetFlip := by
    change IsIso targetFlipIso.hom
    infer_instance
  exact IsPushout.of_horiz_isIso ⟨rfl⟩

/-- The flipped chart legs still compose to the two original comparison legs. -/
example : sourceFlip ≫ sourceFlip = 𝟙 (Bool : Type) ∧
    targetFlip ≫ targetFlip = 𝟙 (Bits : Type) :=
  ⟨sourceFlip_cancel, targetFlip_cancel⟩

private def leftLeg : (Bool : Type) ⟶ Bool := TypeCat.ofHom (fun _ => false)

private def rightLeg : (Bits : Type) ⟶ Bool := TypeCat.ofHom (Sum.elim (fun _ => false) id)

private def plainWhole : (Bits : Type) ⟶ Bool := original.desc leftLeg rightLeg rfl

private def flippedWhole : (Bits : Type) ⟶ Bool := flipped.desc leftLeg rightLeg rfl

private def transportedWhole : (Bits : Type) ⟶ Bool :=
  flipped.desc leftLeg (targetFlip ≫ rightLeg) rfl

private def plainScalar : (Bits : Type) ⟶ Bool :=
  original.desc leftLeg (𝟙 (Bits : Type) ≫ rightLeg) rfl

private def flippedScalar : (Bits : Type) ⟶ Bool :=
  original.desc leftLeg (targetFlip ≫ rightLeg) rfl

private theorem plainWhole_eq : plainWhole = rightLeg :=
  (Category.id_comp plainWhole).symm.trans (original.inr_desc leftLeg rightLeg rfl)

private theorem plainScalar_eq : plainScalar = rightLeg :=
  (Category.id_comp plainScalar).symm.trans
    ((original.inr_desc leftLeg (𝟙 (Bits : Type) ≫ rightLeg) rfl).trans (Category.id_comp _))

private theorem flippedScalar_eq : flippedScalar = targetFlip ≫ rightLeg :=
  (Category.id_comp flippedScalar).symm.trans
    (original.inr_desc leftLeg (targetFlip ≫ rightLeg) rfl)

private theorem undoTargetFlip {map leg : (Bits : Type) ⟶ Bool}
    (h : targetFlip ≫ map = leg) : map = targetFlip ≫ leg := by
  calc
    map = (𝟙 (Bits : Type)) ≫ map := (Category.id_comp map).symm
    _ = targetFlip ≫ (targetFlip ≫ map) := by rw [← Category.assoc, targetFlip_cancel]
    _ = targetFlip ≫ leg := congrArg (fun k => targetFlip ≫ k) h

private theorem flippedWhole_eq : flippedWhole = targetFlip ≫ rightLeg :=
  undoTargetFlip (flipped.inr_desc leftLeg rightLeg rfl)

/-- Each whole descent matches its own scalar chart. -/
example : plainWhole = plainScalar ∧ flippedWhole = flippedScalar :=
  ⟨plainWhole_eq.trans plainScalar_eq.symm, flippedWhole_eq.trans flippedScalar_eq.symm⟩

private theorem right_false_values :
    plainScalar (Sum.inr false) = false ∧ flippedWhole (Sum.inr false) = true := by
  exact ⟨congrArg (fun k : (Bits : Type) ⟶ Bool => k (Sum.inr false)) plainScalar_eq,
    congrArg (fun k : (Bits : Type) ⟶ Bool => k (Sum.inr false)) flippedWhole_eq⟩

/-- Mixing the flipped whole witness with the unflipped scalar chart fails. -/
example : flippedWhole ≠ plainScalar := by
  intro h
  have hPoint := congrArg (fun k : (Bits : Type) ⟶ Bool => k (Sum.inr false)) h
  exact Bool.false_ne_true
    (right_false_values.1.symm.trans (hPoint.symm.trans right_false_values.2))

/-- Transport the right leg, while the constant left leg is unchanged by the source flip. -/
example : transportedWhole = plainWhole := by
  calc
    transportedWhole = targetFlip ≫ (targetFlip ≫ rightLeg) :=
      undoTargetFlip (flipped.inr_desc leftLeg (targetFlip ≫ rightLeg) rfl)
    _ = rightLeg := by rw [← Category.assoc, targetFlip_cancel, Category.id_comp]
    _ = plainWhole := plainWhole_eq.symm

end

end StockMixedWitnessDescent
