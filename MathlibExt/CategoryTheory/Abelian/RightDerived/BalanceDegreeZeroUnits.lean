/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveBifunctorBalanceNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDualityUnit
public meta import Lean.Elab.Tactic.Omega

/-!
# Degree-zero units of the two balance comparisons

In total degree zero the common projective bicomplex has only its (0,0)
cell. The two augmentations on that cell agree by the original bifunctor
naturality square. The left-derived balance therefore preserves its two
native augmentations. Opposite duality and the normalized right/op
comparison give the two right-derived unit equations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u₁ v₁ u₂ v₂ uE vE

namespace CategoryTheory.Functor

section Left

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasProjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasProjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [ProjectivePartialExact F] {X : C₁} {Y : C₂}

private instance balanceDegreeZero_hasTotal
    (B : HomologicalComplex₂ E (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :
    B.HasTotal (ComplexShape.down ℕ) := HomologicalComplex₂.hasTotalDownNat B

private theorem firstReader_unit_term_zero (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) :
    (projectiveResolutionBifunctorTotal F P Q).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀ (projectiveResolutionBifunctorTotal F P Q)).inv ≫
        (projectiveBifunctorFirstDerivedReader F P Q 0).hom ≫
        (F.flip.obj Y).fromLeftDerivedZero.app X =
      (projectiveResolutionBifunctorRightTotalAugmentation F P Q).f 0 ≫
        (projectiveResolutionBifunctorRightSingleTotalIso F P Q).inv.f 0 ≫
        (F.flip.obj Y).map (P.π.f 0) := by
  rw [P.fromLeftDerivedZero_eq]
  simp only [projectiveBifunctorFirstDerivedReader, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, homologyMapIso, Category.assoc, Iso.inv_hom_id_assoc]
  rw [ChainComplex.isoHomologyι₀_inv_naturality_assoc, p_opcyclesMap_assoc,
    ChainComplex.isoHomologyι₀_inv_naturality_assoc, p_opcyclesMap_assoc,
    Iso.inv_hom_id_assoc, ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']

private theorem secondReader_unit_term_zero (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) :
    (projectiveResolutionBifunctorTotal F P Q).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀ (projectiveResolutionBifunctorTotal F P Q)).inv ≫
        (projectiveBifunctorSecondDerivedReader F P Q 0).hom ≫
        (F.obj X).fromLeftDerivedZero.app Y =
      (projectiveResolutionBifunctorLeftTotalAugmentation F P Q).f 0 ≫
        (projectiveResolutionBifunctorLeftSingleTotalIso F P Q).inv.f 0 ≫
        (F.obj X).map (Q.π.f 0) := by
  rw [Q.fromLeftDerivedZero_eq]
  simp only [projectiveBifunctorSecondDerivedReader, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, homologyMapIso, Category.assoc, Iso.inv_hom_id_assoc]
  rw [ChainComplex.isoHomologyι₀_inv_naturality_assoc, p_opcyclesMap_assoc,
    ChainComplex.isoHomologyι₀_inv_naturality_assoc, p_opcyclesMap_assoc,
    Iso.inv_hom_id_assoc, ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']

/-- The actual-resolution left balance preserves both native degree-zero augmentations. -/
@[reassoc]
theorem projectiveBifunctorLeftDerivedBalanceIso_unit
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    (projectiveBifunctorLeftDerivedBalanceIso F P Q 0).hom ≫
        (F.obj X).fromLeftDerivedZero.app Y = (F.flip.obj Y).fromLeftDerivedZero.app X := by
  apply (cancel_epi (projectiveBifunctorFirstDerivedReader F P Q 0).hom).1
  rw [← Category.assoc, projectiveBifunctorLeftDerivedBalanceIso_reader]
  apply (cancel_epi ((projectiveResolutionBifunctorTotal F P Q).pOpcycles 0 ≫
    (ChainComplex.isoHomologyι₀ (projectiveResolutionBifunctorTotal F P Q)).inv)).1
  simp only [Category.assoc]
  rw [firstReader_unit_term_zero, secondReader_unit_term_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 0 at hpq
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst p
  subst q
  have hL := ((HomologicalComplex.eval E (ComplexShape.down ℕ) 0).mapIso
    (projectiveResolutionBifunctorLeftSingleTotalIso F P Q)).hom_inv_id_assoc
      ((F.obj X).map (Q.π.f 0))
  have hR := ((HomologicalComplex.eval E (ComplexShape.down ℕ) 0).mapIso
    (projectiveResolutionBifunctorRightSingleTotalIso F P Q)).hom_inv_id_assoc
      ((F.flip.obj Y).map (P.π.f 0))
  simp only [Category.assoc, projectiveResolutionBifunctorLeftTotalAugmentation_eq_native,
    projectiveResolutionBifunctorRightTotalAugmentation, HomologicalComplex₂.ιTotal_map_assoc,
    projectiveResolutionBifunctorLeftAugmentation_f_f,
    projectiveResolutionBifunctorRightAugmentation_f_f]
  rw [← projectiveResolutionBifunctorLeftSingleTotalIso_hom_f,
    ← projectiveResolutionBifunctorRightSingleTotalIso_hom_f, hL, hR]
  exact (F.map (P.π.f 0)).naturality (Q.π.f 0) |>.symm

/-- The canonical left comparison preserves the same augmentations. -/
@[reassoc]
theorem leftDerivedBalanceObjectIso_unit (X : C₁) (Y : C₂) :
    (leftDerivedBalanceObjectIso F X Y 0).hom ≫ (F.obj X).fromLeftDerivedZero.app Y =
      (F.flip.obj Y).fromLeftDerivedZero.app X := by
  rw [leftDerivedBalanceObjectIso_eq_of_resolutions F
    (projectiveResolution X) (projectiveResolution Y)]
  exact projectiveBifunctorLeftDerivedBalanceIso_unit F _ _

end Left

section Right

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasInjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasInjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [InjectivePartialExact F]

/-- The canonical right balance preserves the original native degree-zero units. -/
@[reassoc]
theorem rightDerivedBalanceObjectIso_unit (X : C₁) (Y : C₂) :
    (F.flip.obj Y).toRightDerivedZero.app X ≫ (rightDerivedBalanceObjectIso F X Y 0).hom =
      (F.obj X).toRightDerivedZero.app Y := by
  apply (cancel_mono ((F.obj X).rightDerivedOpIsoApp 0 Y).hom).1
  rw [rightDerivedBalanceObjectIso_eq_op]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, rightDerivedOpIsoApp_unit, rightDerivedOpIsoApp_unit]
  have h := congrArg Quiver.Hom.unop
    (leftDerivedBalanceObjectIso_unit (F.op ⋙ Functor.opHom C₂ E) (op X) (op Y))
  simp only [unop_comp] at h
  rw [← h, Category.assoc, ← unop_comp, Iso.inv_hom_id, unop_id, Category.comp_id]

/-- Computing balance with the original supplied resolutions retains the same units. -/
@[reassoc]
theorem injectiveBifunctorRightDerivedBalanceIso_unit
    {X : C₁} {Y : C₂} (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    (F.flip.obj Y).toRightDerivedZero.app X ≫
        (injectiveBifunctorRightDerivedBalanceIso F I J 0).hom =
      (F.obj X).toRightDerivedZero.app Y := by
  rw [← rightDerivedBalanceObjectIso_eq_of_resolutions]
  exact rightDerivedBalanceObjectIso_unit F X Y

end Right

end CategoryTheory.Functor
