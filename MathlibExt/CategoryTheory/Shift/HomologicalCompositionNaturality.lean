/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import Mathlib.CategoryTheory.Shift.ShiftSequence
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Tactic

/-!
# Coefficient naturality of composed homological shift sequences

The native shift sequence on `Φ ⋙ H` is the sequence `Φ ⋙ H.shift n`.
Its shifted morphism is the shifted morphism of `H` after the original
commutation isomorphism of `Φ`. A natural transformation `Φ → Ψ` that
commutes with the shifts consequently commutes with these shifted maps
and with the connecting maps of the original triangles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] [HasShift C ℤ]
  {D : Type uD} [Category.{vD} D] [HasShift D ℤ]
  {A : Type uA} [Category.{vA} A]
  (Φ : C ⥤ D) [Φ.CommShift ℤ]
  (H : D ⥤ A) [H.ShiftSequence ℤ]

/-- The native composition shift sequence evaluates a shifted morphism
using the original commutation isomorphism of the first functor. -/
theorem homologicalComposition_shiftMap
    {X Y : C} {m : ℤ} (f : X ⟶ Y⟦m⟧) (a a' : ℤ) (ha : m+a = a') :
    letI : (Φ ⋙ H).ShiftSequence ℤ :=
      Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
    (Φ ⋙ H).shiftMap f a a' ha =
      H.shiftMap (Φ.map f ≫ (Φ.commShiftIso m).hom.app Y) a a' ha := by
  letI : (Φ ⋙ H).ShiftSequence ℤ :=
    Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
  simp only [Functor.shiftMap, Functor.shift, Functor.shiftIso,
    Functor.ShiftSequence.leftComp, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    whiskerRight_app, whiskerLeft_app, Functor.comp_map,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]

variable {Φ} {Ψ : C ⥤ D} [Ψ.CommShift ℤ] (α : Φ ⟶ Ψ) [α.CommShift ℤ]

/-- The original coefficient transformation preserves the native
composition shift isomorphism, with its original integer shift. -/
@[reassoc]
theorem homologicalComposition_shiftIso_coefficient
    (X : C) (m a a' : ℤ) (ha : m+a = a') :
    letI : (Φ ⋙ H).ShiftSequence ℤ :=
      Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
    letI : (Ψ ⋙ H).ShiftSequence ℤ :=
      Functor.ShiftSequence.leftComp (Iso.refl (Ψ ⋙ H)) ℤ
    (H.shift a).map (α.app (X⟦m⟧)) ≫ ((Ψ ⋙ H).shiftIso m a a' ha).hom.app X =
      ((Φ ⋙ H).shiftIso m a a' ha).hom.app X ≫ (H.shift a').map (α.app X) := by
  letI : (Φ ⋙ H).ShiftSequence ℤ :=
    Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
  letI : (Ψ ⋙ H).ShiftSequence ℤ :=
    Functor.ShiftSequence.leftComp (Iso.refl (Ψ ⋙ H)) ℤ
  simp only [Functor.shiftIso, Functor.shift, Functor.ShiftSequence.leftComp,
    Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app,
    Functor.comp_map, Category.id_comp, Category.comp_id]
  change (H.shift a).map (α.app (X⟦m⟧)) ≫
      ((H.shift a).map ((Ψ.commShiftIso m).hom.app X) ≫
        (H.shiftIso m a a' ha).hom.app (Ψ.obj X)) =
    ((H.shift a).map ((Φ.commShiftIso m).hom.app X) ≫
      (H.shiftIso m a a' ha).hom.app (Φ.obj X)) ≫ (H.shift a').map (α.app X)
  calc
    (H.shift a).map (α.app (X⟦m⟧)) ≫
        ((H.shift a).map ((Ψ.commShiftIso m).hom.app X) ≫
          (H.shiftIso m a a' ha).hom.app (Ψ.obj X)) =
      (H.shift a).map (α.app (X⟦m⟧) ≫ (Ψ.commShiftIso m).hom.app X) ≫
        (H.shiftIso m a a' ha).hom.app (Ψ.obj X) := by
          simp only [Functor.map_comp, Category.assoc]
    _ = (H.shift a).map ((Φ.commShiftIso m).hom.app X ≫ (α.app X)⟦m⟧') ≫
        (H.shiftIso m a a' ha).hom.app (Ψ.obj X) := by rw [← α.shift_app_comm]
    _ = (H.shift a).map ((Φ.commShiftIso m).hom.app X) ≫
        ((H.shift a).map ((α.app X)⟦m⟧') ≫
          (H.shiftIso m a a' ha).hom.app (Ψ.obj X)) := by
          simp only [Functor.map_comp, Category.assoc]
    _ = (H.shift a).map ((Φ.commShiftIso m).hom.app X) ≫
        ((H.shiftIso m a a' ha).hom.app (Φ.obj X) ≫ (H.shift a').map (α.app X)) := by
          rw [H.shiftIso_hom_naturality]
    _ = ((H.shift a).map ((Φ.commShiftIso m).hom.app X) ≫
        (H.shiftIso m a a' ha).hom.app (Φ.obj X)) ≫ (H.shift a').map (α.app X) :=
          (Category.assoc _ _ _).symm

/-- A shift-compatible coefficient transformation preserves the
original shifted morphism after composition with the homological sequence. -/
@[reassoc]
theorem homologicalComposition_shiftMap_coefficient
    {X Y : C} {m : ℤ} (f : X ⟶ Y⟦m⟧) (a a' : ℤ) (ha : m+a = a') :
    letI : (Φ ⋙ H).ShiftSequence ℤ :=
      Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
    letI : (Ψ ⋙ H).ShiftSequence ℤ :=
      Functor.ShiftSequence.leftComp (Iso.refl (Ψ ⋙ H)) ℤ
    (H.shift a).map (α.app X) ≫ (Ψ ⋙ H).shiftMap f a a' ha =
      (Φ ⋙ H).shiftMap f a a' ha ≫ (H.shift a').map (α.app Y) := by
  letI : (Φ ⋙ H).ShiftSequence ℤ :=
    Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
  letI : (Ψ ⋙ H).ShiftSequence ℤ :=
    Functor.ShiftSequence.leftComp (Iso.refl (Ψ ⋙ H)) ℤ
  have hc : α.app X ≫ Ψ.map f ≫ (Ψ.commShiftIso m).hom.app Y =
      Φ.map f ≫ (Φ.commShiftIso m).hom.app Y ≫ (α.app Y)⟦m⟧' := by
    rw [← Category.assoc, ← α.naturality f, Category.assoc, ← α.shift_app_comm]
  rw [homologicalComposition_shiftMap, homologicalComposition_shiftMap]
  dsimp only [Functor.shiftMap]
  calc
    (H.shift a).map (α.app X) ≫
        (H.shift a).map (Ψ.map f ≫ (Ψ.commShiftIso m).hom.app Y) ≫
        (H.shiftIso m a a' ha).hom.app (Ψ.obj Y) =
      (H.shift a).map (α.app X ≫ Ψ.map f ≫ (Ψ.commShiftIso m).hom.app Y) ≫
        (H.shiftIso m a a' ha).hom.app (Ψ.obj Y) := by
          simp only [Functor.map_comp, Category.assoc]
    _ = (H.shift a).map
        (Φ.map f ≫ (Φ.commShiftIso m).hom.app Y ≫ (α.app Y)⟦m⟧') ≫
        (H.shiftIso m a a' ha).hom.app (Ψ.obj Y) := by rw [hc]
    _ = (H.shift a).map (Φ.map f ≫ (Φ.commShiftIso m).hom.app Y) ≫
        ((H.shift a).map ((α.app Y)⟦m⟧') ≫
          (H.shiftIso m a a' ha).hom.app (Ψ.obj Y)) := by
          simp only [Functor.map_comp, Category.assoc]
    _ = (H.shift a).map (Φ.map f ≫ (Φ.commShiftIso m).hom.app Y) ≫
        ((H.shiftIso m a a' ha).hom.app (Φ.obj Y) ≫ (H.shift a').map (α.app Y)) := by
          rw [H.shiftIso_hom_naturality]
    _ = ((H.shift a).map (Φ.map f ≫ (Φ.commShiftIso m).hom.app Y) ≫
        (H.shiftIso m a a' ha).hom.app (Φ.obj Y)) ≫ (H.shift a').map (α.app Y) :=
          (Category.assoc _ _ _).symm

section Triangles

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- The native composition sequence has exactly the connecting map
of the original triangle after the first functor's native triangle map. -/
theorem homologicalComposition_homologySequenceδ
    (T : Triangle C) (a a' : ℤ) (ha : a+1 = a') :
    letI : (Φ ⋙ H).ShiftSequence ℤ :=
      Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
    (Φ ⋙ H).homologySequenceδ T a a' ha =
      H.homologySequenceδ (Φ.mapTriangle.obj T) a a' ha := by
  letI : (Φ ⋙ H).ShiftSequence ℤ :=
    Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
  exact homologicalComposition_shiftMap Φ H T.mor₃ a a' (by omega)

/-- Coefficient maps commute with the actual connecting map of every
original triangle through the native composition shift sequence. -/
@[reassoc]
theorem homologicalComposition_homologySequenceδ_coefficient
    (T : Triangle C) (a a' : ℤ) (ha : a+1 = a') :
    letI : (Φ ⋙ H).ShiftSequence ℤ :=
      Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
    letI : (Ψ ⋙ H).ShiftSequence ℤ :=
      Functor.ShiftSequence.leftComp (Iso.refl (Ψ ⋙ H)) ℤ
    (H.shift a).map (α.app T.obj₃) ≫ (Ψ ⋙ H).homologySequenceδ T a a' ha =
      (Φ ⋙ H).homologySequenceδ T a a' ha ≫ (H.shift a').map (α.app T.obj₁) := by
  letI : (Φ ⋙ H).ShiftSequence ℤ :=
    Functor.ShiftSequence.leftComp (Iso.refl (Φ ⋙ H)) ℤ
  letI : (Ψ ⋙ H).ShiftSequence ℤ :=
    Functor.ShiftSequence.leftComp (Iso.refl (Ψ ⋙ H)) ℤ
  exact homologicalComposition_shiftMap_coefficient H α T.mor₃ a a' (by omega)

end Triangles

end CategoryTheory.Functor
