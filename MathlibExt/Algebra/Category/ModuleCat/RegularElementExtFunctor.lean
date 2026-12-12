/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyonedaSourceNaturality
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Functorial principal-quotient Ext and balanced right derivation

For a left-regular a in R, the first Ext functor from R/aR is naturally
the additive coefficient-action cokernel functor. Applying Hom to injective
resolutions gives the right derived Hom functor; its comparison with Ext
and the projective principal-quotient computation give the same cokernel
functor. Source maps of principal presentations act on this functor by
the relation-module coefficient.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v

namespace ModuleCat.RegularElement

variable (R : Type u) [Ring R]

private abbrev C := ModuleCat.{max u v} Rᵐᵒᵖ
private abbrev G : C R ⥤ AddCommGrpCat.{max u v} := forget₂ _ _

/-- The coefficient-action cokernel is a functor of right R-modules.
Its maps are the existing cokernel maps of the original coefficient maps. -/
def coefficientCokernelFunctor (a : R) : C R ⥤ AddCommGrpCat.{max u v} where
  obj M := coefficientRightCokernel R a M
  map g := coefficientRightCokernelMap R a g
  map_id M := by
    apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1
    rw [coefficientRightCokernelMap_π]
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp g h := by
    apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a _)))).1
    rw [← Category.assoc, coefficientRightCokernelMap_π,
      Category.assoc, coefficientRightCokernelMap_π, coefficientRightCokernelMap_π]
    simp only [Functor.map_comp, Category.assoc]

/-- The source-identity presentation map gives the original coefficient cokernel map. -/
theorem coefficientPresentationCokernelMap_identity_source (a : R)
    (h : a * 1 = 1 * a) {M M' : C R} (g : M ⟶ M') :
    coefficientPresentationCokernelMap R a a 1 1 h g = coefficientRightCokernelMap R a g := by
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1
  rw [coefficientPresentationCokernelMap_π, coefficientRightCokernelMap_π]
  apply AddCommGrpCat.ext
  intro m
  change (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M'))).hom
      (g.hom ((1 : Rᵐᵒᵖ) • m)) =
    (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M'))).hom (g.hom m)
  rw [one_smul]

/-- The principal-quotient first Ext reader is a natural isomorphism of
coefficient functors, obtained from the two-term projective presentation. -/
def quotientExtOneNaturalIso (a : R) (ha : IsLeftRegular a) :
    extFunctorObj (quotient.{u, v} R a) 1 ≅ coefficientCokernelFunctor R a :=
  NatIso.ofComponents (fun M => quotientExtOneIso R M a ha) (fun g => by
    let h : a * 1 = 1 * a := by simp
    have hn := quotientExtOneIso_naturality R a a 1 1 ha ha h g
    rw [quotientMap_identity] at hn
    simpa only [op_id, Functor.map_id, NatTrans.id_app, Category.id_comp,
      coefficientPresentationCokernelMap_identity_source] using hn)

/-- Computing Hom on injective resolutions and then applying the projective
principal-quotient reader identifies R¹Hom_R(R/aR,-) with the coefficient cokernel functor. -/
def principalQuotientRightDerivedIso (a : R) (ha : IsLeftRegular a) :
    (preadditiveCoyoneda.obj (Opposite.op (quotient.{u, v} R a))).rightDerived 1 ≅
      coefficientCokernelFunctor R a :=
  (CategoryTheory.Abelian.rightDerivedCoyonedaIsoExtFunctorObj (quotient.{u, v} R a) 1) ≪≫
    quotientExtOneNaturalIso R a ha

/-- A map of principal presentations gives a natural transformation of
coefficient cokernel functors through the computed first Ext readers. -/
def sourceCokernelTransformation (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a') :
    coefficientCokernelFunctor R a ⟶ coefficientCokernelFunctor R a' :=
  (quotientExtOneNaturalIso R a ha).inv ≫
    (extFunctor 1).map (quotientMap.{u, v} R a a' t s h).op ≫
    (quotientExtOneNaturalIso R a' ha').hom

/-- The natural source transformation is the cokernel map with representative m*t. -/
theorem sourceCokernelTransformation_app (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a') (M : C R) :
    (sourceCokernelTransformation R a a' t s ha ha' h).app M =
      coefficientPresentationCokernelMap R a a' t s h (𝟙 M) := by
  have hn := quotientExtOneIso_naturality R a a' t s ha ha' h (𝟙 M)
  simp only [Functor.map_id, Category.id_comp] at hn
  change (quotientExtOneIso R M a ha).inv ≫
      ((extFunctor 1).map (quotientMap.{u, v} R a a' t s h).op).app M ≫
      (quotientExtOneIso R M a' ha').hom = _
  rw [hn]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The first Ext source map commutes with its coefficient-action cokernel reader. -/
@[reassoc]
theorem sourceCokernelTransformation_reader (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a') :
    (extFunctor 1).map (quotientMap.{u, v} R a a' t s h).op ≫
        (quotientExtOneNaturalIso R a' ha').hom =
      (quotientExtOneNaturalIso R a ha).hom ≫
        sourceCokernelTransformation R a a' t s ha ha' h := by
  simp only [sourceCokernelTransformation, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- The right-derived Hom reader is natural in the principal-quotient source
map as well as in its coefficient. The source action is the induced natural
transformation on right-derived Hom, and its cokernel component is m*t. -/
@[reassoc]
theorem principalQuotientRightDerivedIso_source (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a') :
    NatTrans.rightDerived
        (preadditiveCoyoneda.map (quotientMap.{u, v} R a a' t s h).op) 1 ≫
      (principalQuotientRightDerivedIso R a' ha').hom =
    (principalQuotientRightDerivedIso R a ha).hom ≫
      sourceCokernelTransformation R a a' t s ha ha' h := by
  change NatTrans.rightDerived
      (preadditiveCoyoneda.map (quotientMap.{u, v} R a a' t s h).op) 1 ≫
        (Abelian.rightDerivedCoyonedaIsoExtFunctorObj (quotient.{u, v} R a') 1).hom ≫
        (quotientExtOneNaturalIso R a' ha').hom =
    ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj (quotient.{u, v} R a) 1).hom ≫
      (quotientExtOneNaturalIso R a ha).hom) ≫
        sourceCokernelTransformation R a a' t s ha ha' h
  rw [← Category.assoc,
    DerivedCoyoneda.rightDerivedCoyonedaIsoExtFunctorObj_source_naturality,
    Category.assoc, sourceCokernelTransformation_reader]

/-- The cokernel projection is a natural transformation from the underlying
coefficient group to its coefficient-action cokernel. -/
def coefficientCokernelProjection (a : R) : G R ⟶ coefficientCokernelFunctor R a where
  app M := cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))
  naturality g := (coefficientRightCokernelMap_π R a g).symm

/-- The standard degree-zero-to-one contravariant connecting map is natural
in its coefficient and retains its degree-one minus sign. -/
def connectingTransformation (a : R) (ha : IsLeftRegular a) :
    extFunctorObj (rightRegular.{u, v} R) 0 ⟶ extFunctorObj (quotient.{u, v} R a) 1 where
  app M := AddCommGrpCat.ofHom (Ext.δ (Y := M) (sequence_shortExact.{u, v} R a ha) 0 1 rfl)
  naturality g := by
    apply AddCommGrpCat.ext
    intro e
    have h : a * 1 = 1 * a := by simp
    have hn := connecting_naturality R a a 1 1 ha ha h g e
    rw [quotientMap_identity, leftMultiplication_one] at hn
    simpa only [Ext.mk₀_id_comp] using hn

/-- On a regular Hom representative, the natural connecting transformation
followed by the principal-quotient reader is the negative cokernel projection. -/
theorem connectingTransformation_reader_apply (a : R) (ha : IsLeftRegular a)
    (M : C R) (m : M) :
    (((connectingTransformation R a ha) ≫ (quotientExtOneNaturalIso R a ha).hom).app M).hom
        (Ext.mk₀ (regularHomFrom R M m)) =
      -((coefficientCokernelProjection R a).app M).hom m :=
  connecting_coordinates R a ha m

end ModuleCat.RegularElement
