/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Biequivalence

/-!
# Identity-cap comparisons for bicategory strictification

The specified hom-category unit and counit are compatible with the actual
identity constraints of evaluation and singleton. The empty word and the
singleton identity remain distinct; the comparisons use their genuine
isomorphism. These equations support the adjoint-equivalence comparisons
used in bicategory strictification (Gurski, Proposition 6.1.7).
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The whole chosen unit at the empty word is the actual unequal-length
empty-to-singleton-identity isomorphism. -/
theorem unitIso_nil (a : B) :
    (unitIso a a).app (Path.nil : HomCategory a a) = emptyIdentityIso a := by
  apply Iso.ext
  rfl

/-- The whole chosen counit at the original identity is its original left unitor. -/
theorem counitIso_id (a : B) :
    (counitIso a a).app (𝟙 a) = λ_ (𝟙 a) := by
  apply Iso.ext
  rfl

/-- The actual singleton hom functor maps the checked structural identity cap
to the identity of the literal singleton identity word. -/
theorem singletonFunctor_map_identity_cap (a : B) :
    (singletonFunctor a a).map (structuralPathMapId a).hom =
      @CategoryStruct.id (@HomCategory B instB a a)
      (inferInstance : Category.{w}
        (InducedCategory
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
          (@pathEval B instB a a))).toCategoryStruct
        ((𝟙 a).toPath : @HomCategory B instB a a) := by
  have hI := congrArg
    (fun e : (𝟙 a : a ⟶ a) ≅ (𝟙 a : a ⟶ a) => e.hom)
    (structuralPathMapId_eq_refl a)
  change (structuralPathMapId a).hom =
    @CategoryStruct.id (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
    (instB.homCategory a a).toCategoryStruct (𝟙 a) at hI
  have hMap := congrArg
    (fun z : (𝟙 a : a ⟶ a) ⟶ (𝟙 a : a ⟶ a) =>
      (singletonFunctor a a).map z) hI
  exact hMap.trans
    (@Functor.map_id (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a) (instB.homCategory a a)
      (@HomCategory B instB a a) (inferInstanceAs (Category.{w}
        (InducedCategory
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
          (@pathEval B instB a a))))
      (@singletonFunctor B instB a a) (𝟙 a))

/-- Genuine unit identity compatibility with the actual singleton-to-empty
inverse cap. It does not identify those distinct word objects. -/
theorem comparison_unit_identity (a : B) :
    ((unitIso a a).app (Path.nil : HomCategory a a)).hom ≫
        (singletonFunctor a a).map (structuralPathMapId a).hom ≫
        (emptyIdentityIso a).inv =
      @CategoryStruct.id (@HomCategory B instB a a)
      (inferInstance : Category.{w}
        (InducedCategory
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
          (@pathEval B instB a a))).toCategoryStruct (Path.nil : @HomCategory B instB a a) := by
  change (emptyIdentityIso a).hom ≫
      (singletonFunctor a a).map (structuralPathMapId a).hom ≫
      (emptyIdentityIso a).inv =
    @CategoryStruct.id (@HomCategory B instB a a)
      (inferInstance : Category.{w}
        (InducedCategory
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
          (@pathEval B instB a a))).toCategoryStruct
      (Path.nil : @HomCategory B instB a a)
  let HC : Category.{w} (HomCategory a a) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
        (@pathEval B instB a a)))
  have hPaste :
      (emptyIdentityIso a).hom ≫
          (singletonFunctor a a).map (structuralPathMapId a).hom ≫
          (emptyIdentityIso a).inv =
        (emptyIdentityIso a).hom ≫
          @CategoryStruct.id (@HomCategory B instB a a) HC.toCategoryStruct
            ((𝟙 a).toPath : @HomCategory B instB a a) ≫
          (emptyIdentityIso a).inv :=
    congrArg
      (fun z : @Quiver.Hom (@HomCategory B instB a a) HC.toCategoryStruct.toQuiver
          ((𝟙 a).toPath : @HomCategory B instB a a)
          ((𝟙 a).toPath : @HomCategory B instB a a) =>
        (emptyIdentityIso a).hom ≫ z ≫ (emptyIdentityIso a).inv)
      (singletonFunctor_map_identity_cap a)
  have hTail :
      @CategoryStruct.id (@HomCategory B instB a a)
      (inferInstance : Category.{w}
        (InducedCategory
          (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
          (@pathEval B instB a a))).toCategoryStruct
        ((𝟙 a).toPath : @HomCategory B instB a a) ≫ (emptyIdentityIso a).inv =
        (emptyIdentityIso a).inv :=
    HC.id_comp (emptyIdentityIso a).inv
  exact hPaste.trans
    ((congrArg
      (fun z : @Quiver.Hom (@HomCategory B instB a a) HC.toCategoryStruct.toQuiver
          ((𝟙 a).toPath : @HomCategory B instB a a)
          (Path.nil : @HomCategory B instB a a) =>
        (emptyIdentityIso a).hom ≫ z) hTail).trans
      (emptyIdentityIso a).hom_inv_id)

/-- Genuine counit identity compatibility, using evaluation of the actual
singleton-to-empty inverse and the same native structural identity cap. -/
theorem comparison_counit_identity (a : B) :
    ((counitIso a a).app (𝟙 a)).hom =
      (evaluationFunctor a a).map (emptyIdentityIso a).inv ≫
        (structuralPathMapId a).hom := by
  have hV :
      (evaluationFunctor a a).map (emptyIdentityIso a).inv =
        (λ_ (𝟙 a)).hom :=
    rfl
  have hI := congrArg
    (fun e : (𝟙 a : a ⟶ a) ≅ (𝟙 a : a ⟶ a) => e.hom)
    (structuralPathMapId_eq_refl a)
  change (structuralPathMapId a).hom =
    @CategoryStruct.id (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
    (instB.homCategory a a).toCategoryStruct (𝟙 a) at hI
  rw [counitIso_id, hV, hI]
  exact ((instB.homCategory a a).comp_id (λ_ (𝟙 a)).hom).symm


end CategoryTheory.Bicategory.StrictificationHom
