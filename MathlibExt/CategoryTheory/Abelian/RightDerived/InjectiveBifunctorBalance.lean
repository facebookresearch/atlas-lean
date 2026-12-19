/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveBifunctorExactness

/-!
# Balance of the two partial right derivations

For a biadditive functor F between independent abelian categories, the
opposites of two supplied injective resolutions give the projective
resolutions of the opposite bifunctor. Its common projective total supplies
a cochain complex after unop. The two right-derived objects have canonical
readers into the homology of that same complex, and their ratio gives balance.

Exactness is required only for partial functors at injective inputs. The
original projective-total augmentation equations are retained under unop.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u₁ v₁ u₂ v₂ uE vE

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasInjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasInjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [InjectivePartialExact F] {X : C₁} {Y : C₂}

/-- The cochain total is the unop of the existing common projective total
on the opposite original injective resolutions. -/
def injectiveResolutionBifunctorTotal (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    CochainComplex E ℕ :=
  (projectiveResolutionBifunctorTotal (F.op ⋙ Functor.opHom C₂ E)
    (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)).unop

/-- The first right-derived object is read into the homology of the common total. -/
def injectiveBifunctorFirstDerivedReader
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    ((F.flip.obj Y).rightDerived n).obj X ≅ (injectiveResolutionBifunctorTotal F I J).homology n :=
  (F.flip.obj Y).rightDerivedOpIsoApp n X ≪≫
    (projectiveBifunctorFirstDerivedReader (F.op ⋙ Functor.opHom C₂ E)
      (injectiveResolutionOpProj I) (injectiveResolutionOpProj J) n).unop ≪≫
        ((projectiveResolutionBifunctorTotal (F.op ⋙ Functor.opHom C₂ E)
          (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)).homologyUnop n).symm

/-- The second right-derived object is read into the homology of the same total. -/
def injectiveBifunctorSecondDerivedReader
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    ((F.obj X).rightDerived n).obj Y ≅ (injectiveResolutionBifunctorTotal F I J).homology n :=
  (F.obj X).rightDerivedOpIsoApp n Y ≪≫
    (projectiveBifunctorSecondDerivedReader (F.op ⋙ Functor.opHom C₂ E)
      (injectiveResolutionOpProj I) (injectiveResolutionOpProj J) n).unop ≪≫
        ((projectiveResolutionBifunctorTotal (F.op ⋙ Functor.opHom C₂ E)
          (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)).homologyUnop n).symm

/-- Balance is constructed from the two readers of the actual common total. -/
def injectiveBifunctorRightDerivedBalanceIso
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    ((F.flip.obj Y).rightDerived n).obj X ≅ ((F.obj X).rightDerived n).obj Y :=
  injectiveBifunctorFirstDerivedReader F I J n ≪≫
    (injectiveBifunctorSecondDerivedReader F I J n).symm

/-- The balance comparison preserves the common-total reader. -/
@[reassoc]
theorem injectiveBifunctorRightDerivedBalanceIso_reader
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    (injectiveBifunctorRightDerivedBalanceIso F I J n).hom ≫
        (injectiveBifunctorSecondDerivedReader F I J n).hom =
      (injectiveBifunctorFirstDerivedReader F I J n).hom := by
  simp only [injectiveBifunctorRightDerivedBalanceIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Under the native right/op comparison this is the inverse unop of the
original projective balance. -/
theorem injectiveBifunctorRightDerivedBalanceIso_eq_op
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    injectiveBifunctorRightDerivedBalanceIso F I J n =
      (F.flip.obj Y).rightDerivedOpIsoApp n X ≪≫
        (projectiveBifunctorLeftDerivedBalanceIso (F.op ⋙ Functor.opHom C₂ E)
          (injectiveResolutionOpProj I) (injectiveResolutionOpProj J) n).unop.symm ≪≫
            ((F.obj X).rightDerivedOpIsoApp n Y).symm := by
  apply Iso.ext
  dsimp only [injectiveBifunctorRightDerivedBalanceIso,
    injectiveBifunctorFirstDerivedReader, injectiveBifunctorSecondDerivedReader,
    projectiveBifunctorLeftDerivedBalanceIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.unop]
  simp only [unop_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The canonical objectwise balance uses the existing chosen resolutions. -/
def rightDerivedBalanceObjectIso (X : C₁) (Y : C₂) (n : ℕ) :
    ((F.flip.obj Y).rightDerived n).obj X ≅ ((F.obj X).rightDerived n).obj Y :=
  injectiveBifunctorRightDerivedBalanceIso F (injectiveResolution X) (injectiveResolution Y) n

/-- The canonical comparison is the dual of the existing canonical left balance. -/
theorem rightDerivedBalanceObjectIso_eq_op (X : C₁) (Y : C₂) (n : ℕ) :
    rightDerivedBalanceObjectIso F X Y n =
      (F.flip.obj Y).rightDerivedOpIsoApp n X ≪≫
        (leftDerivedBalanceObjectIso (F.op ⋙ Functor.opHom C₂ E) (op X) (op Y) n).unop.symm ≪≫
          ((F.obj X).rightDerivedOpIsoApp n Y).symm := by
  rw [rightDerivedBalanceObjectIso, injectiveBifunctorRightDerivedBalanceIso_eq_op,
    ← leftDerivedBalanceObjectIso_eq_of_resolutions]

/-- Replacing the chosen resolutions by any supplied original resolutions
retains the same balance isomorphism. -/
theorem rightDerivedBalanceObjectIso_eq_of_resolutions
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    rightDerivedBalanceObjectIso F X Y n = injectiveBifunctorRightDerivedBalanceIso F I J n := by
  rw [rightDerivedBalanceObjectIso, injectiveBifunctorRightDerivedBalanceIso_eq_op,
    injectiveBifunctorRightDerivedBalanceIso_eq_op]
  rw [← leftDerivedBalanceObjectIso_eq_of_resolutions,
    ← leftDerivedBalanceObjectIso_eq_of_resolutions]

/-- The first reader retains the unop of the original projective-total
augmentation equation on the supplied injective resolutions. -/
@[reassoc]
theorem injectiveBifunctorFirstDerivedReader_augmentation_op
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    (HomologicalComplex.homologyMapIso
        (projectiveResolutionBifunctorRightSingleTotalIso (F.op ⋙ Functor.opHom C₂ E)
          (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)) n).hom.unop ≫
      ((injectiveResolutionOpProj I).isoLeftDerivedObj (F.flip.obj Y).op n).hom.unop ≫
      ((F.flip.obj Y).rightDerivedOpIsoApp n X).inv ≫
      (injectiveBifunctorFirstDerivedReader F I J n).hom ≫
      ((projectiveResolutionBifunctorTotal (F.op ⋙ Functor.opHom C₂ E)
        (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)).homologyUnop n).hom =
    (HomologicalComplex.homologyMap
      (projectiveResolutionBifunctorRightTotalAugmentation (F.op ⋙ Functor.opHom C₂ E)
        (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)) n).unop := by
  have h := congrArg Quiver.Hom.unop
    (projectiveBifunctorFirstDerivedReader_augmentation (F.op ⋙ Functor.opHom C₂ E)
      (injectiveResolutionOpProj I) (injectiveResolutionOpProj J) n)
  simp only [unop_comp] at h
  simpa only [injectiveBifunctorFirstDerivedReader, Iso.trans_hom, Iso.unop,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using h

/-- The second reader retains the unop of the other original augmentation equation. -/
@[reassoc]
theorem injectiveBifunctorSecondDerivedReader_augmentation_op
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    (HomologicalComplex.homologyMapIso
        (projectiveResolutionBifunctorLeftSingleTotalIso (F.op ⋙ Functor.opHom C₂ E)
          (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)) n).hom.unop ≫
      ((injectiveResolutionOpProj J).isoLeftDerivedObj (F.obj X).op n).hom.unop ≫
      ((F.obj X).rightDerivedOpIsoApp n Y).inv ≫
      (injectiveBifunctorSecondDerivedReader F I J n).hom ≫
      ((projectiveResolutionBifunctorTotal (F.op ⋙ Functor.opHom C₂ E)
        (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)).homologyUnop n).hom =
    (HomologicalComplex.homologyMap
      (projectiveResolutionBifunctorLeftTotalAugmentation (F.op ⋙ Functor.opHom C₂ E)
        (injectiveResolutionOpProj I) (injectiveResolutionOpProj J)) n).unop := by
  have h := congrArg Quiver.Hom.unop
    (projectiveBifunctorSecondDerivedReader_augmentation (F.op ⋙ Functor.opHom C₂ E)
      (injectiveResolutionOpProj I) (injectiveResolutionOpProj J) n)
  simp only [unop_comp] at h
  simpa only [injectiveBifunctorSecondDerivedReader, Iso.trans_hom, Iso.unop,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using h

end CategoryTheory.Functor
