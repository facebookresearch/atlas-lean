/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyCoefficientFunctor
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Whiskering

/-!
# Coefficient families and reindexing of CE spectral sequences

An indexed family of additive coefficient functors defines a diagram of
whole CE spectral sequences whenever its mapped bicomplexes have totals.
This structural condition transfers through coefficient isomorphisms.
Reindexing retains the coefficient maps and the ordinary second-page chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex HomologicalComplex₂

universe uC vC uD vD uJ vJ uJ' vJ' uJ'' vJ''

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)

/-- Existence of the mapped total transfers through a coefficient isomorphism. -/
instance coefficientModels_isClosedUnderIsomorphisms :
    (coefficientModels Q (D := D)).IsClosedUnderIsomorphisms where
  of_iso {F G} e hF := by
    letI : (F.obj.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ) := hF
    let e₀ : F.obj ≅ G.obj := (additiveFunctor C D).ι.mapIso e
    exact HomologicalComplex₂.hasTotal_of_iso
      ((NatIso.mapHomologicalComplex
        (NatIso.mapHomologicalComplex (NatIso.op e₀) (.down ℤ))
          (.down ℤ)).app Q.bicomplex).symm (.down ℤ)

/-- A coefficient family has models when each of its mapped bicomplexes has a total. -/
def coefficientFamilyModels (J : Type uJ) [Category.{vJ} J] :
    ObjectProperty (J ⥤ (C ⥤+ D)) :=
  fun Φ => ∀ j, coefficientModels Q (Φ.obj j)

variable {J : Type uJ} [Category.{vJ} J]
  {J' : Type uJ'} [Category.{vJ'} J']
  {J'' : Type uJ''} [Category.{vJ''} J'']

/-- A coefficient-family isomorphism transports every required mapped total. -/
instance coefficientFamilyModels_isClosedUnderIsomorphisms :
    (coefficientFamilyModels Q (D := D) J).IsClosedUnderIsomorphisms where
  of_iso e hΦ j := (coefficientModels Q (D := D)).prop_of_iso (e.app j) (hΦ j)

private instance coefficientFamilyModel_hasTotal
    (Φ : (coefficientFamilyModels Q (D := D) J).FullSubcategory) (j : J) :
    ((Φ.obj.obj j).obj.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ) := Φ.property j

/-- Indexed coefficient models form a diagram in the structural coefficient category. -/
def coefficientFamilyLiftFunctor :
    (coefficientFamilyModels Q (D := D) J).FullSubcategory ⥤
      (J ⥤ (coefficientModels Q (D := D)).FullSubcategory) where
  obj Φ := (coefficientModels Q (D := D)).lift Φ.obj Φ.property
  map α :=
    { app j := ObjectProperty.homMk (α.hom.app j)
      naturality j k f := by
        apply ObjectProperty.hom_ext
        exact α.hom.naturality f }
  map_id Φ := by
    apply NatTrans.ext
    funext j
    apply ObjectProperty.hom_ext
    rfl
  map_comp α β := by
    apply NatTrans.ext
    funext j
    apply ObjectProperty.hom_ext
    rfl

/-- An indexed coefficient family determines a diagram of whole spectral sequences. -/
def coefficientSpectralSequenceFamilyFunctor :
    (coefficientFamilyModels Q (D := D) J).FullSubcategory ⥤
      (J ⥤ SpectralSequence D (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1) :=
  Q.coefficientFamilyLiftFunctor ⋙
    (Functor.whiskeringRight J (coefficientModels Q (D := D)).FullSubcategory
      (SpectralSequence D (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1)).obj
        Q.coefficientSpectralSequenceFunctor

@[simp]
theorem coefficientSpectralSequenceFamilyFunctor_obj_obj
    (Φ : (coefficientFamilyModels Q (D := D) J).FullSubcategory) (j : J) :
    ((Q.coefficientSpectralSequenceFamilyFunctor.obj Φ).obj j) =
      ((Φ.obj.obj j).obj.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence := rfl

@[simp]
theorem coefficientSpectralSequenceFamilyFunctor_map_app
    {Φ Ψ : (coefficientFamilyModels Q (D := D) J).FullSubcategory}
    (α : Φ ⟶ Ψ) (j : J) :
    (Q.coefficientSpectralSequenceFamilyFunctor.map α).app j =
      ResolutionProductTailCoefficient.spectralSequenceMap Q.bicomplex (α.hom.app j).hom := rfl

/-- Reindexing uses the given index functor and the same coefficient transformations. -/
def coefficientFamilyReindexFunctor (U : J' ⥤ J) :
    (coefficientFamilyModels Q (D := D) J).FullSubcategory ⥤
      (coefficientFamilyModels Q (D := D) J').FullSubcategory :=
  (coefficientFamilyModels Q (D := D) J').lift
    ((coefficientFamilyModels Q (D := D) J).ι ⋙
      (Functor.whiskeringLeft J' J (C ⥤+ D)).obj U)
        (fun Φ j => Φ.property (U.obj j))

@[simp]
theorem coefficientFamilyReindexFunctor_map_app (U : J' ⥤ J)
    {Φ Ψ : (coefficientFamilyModels Q (D := D) J).FullSubcategory}
    (α : Φ ⟶ Ψ) (j : J') :
    ((Q.coefficientFamilyReindexFunctor U).map α).hom.app j = α.hom.app (U.obj j) := rfl

/-- An index transformation acts through the arrows of the original coefficient diagram. -/
def coefficientFamilyReindexMap {U V : J' ⥤ J} (τ : U ⟶ V) :
    Q.coefficientFamilyReindexFunctor U ⟶ Q.coefficientFamilyReindexFunctor V where
  app Φ := ObjectProperty.homMk (Functor.whiskerRight τ Φ.obj)
  naturality Φ Ψ α := by
    apply ObjectProperty.hom_ext
    exact Functor.whiskerLeft_comp_whiskerRight τ α.hom

@[simp]
theorem coefficientFamilyReindexMap_app_hom_app {U V : J' ⥤ J} (τ : U ⟶ V)
    (Φ : (coefficientFamilyModels Q (D := D) J).FullSubcategory) (j : J') :
    ((Q.coefficientFamilyReindexMap τ).app Φ).hom.app j = Φ.obj.map (τ.app j) := rfl

@[simp]
theorem coefficientFamilyReindexMap_id (U : J' ⥤ J) :
    Q.coefficientFamilyReindexMap (𝟙 U) = 𝟙 (Q.coefficientFamilyReindexFunctor U) := by
  apply NatTrans.ext
  funext Φ
  apply ObjectProperty.hom_ext
  exact Functor.whiskerRight_id' Φ.obj

@[simp]
theorem coefficientFamilyReindexMap_comp {U V W : J' ⥤ J} (τ : U ⟶ V) (σ : V ⟶ W) :
    Q.coefficientFamilyReindexMap (τ ≫ σ) =
      Q.coefficientFamilyReindexMap τ ≫ Q.coefficientFamilyReindexMap σ := by
  apply NatTrans.ext
  funext Φ
  apply ObjectProperty.hom_ext
  exact Functor.whiskerRight_comp τ σ Φ.obj

/-- Identity reindexing retains the original family through the native unitor. -/
def coefficientFamilyReindexIdIso :
    Q.coefficientFamilyReindexFunctor (𝟭 J) ≅
      𝟭 (coefficientFamilyModels Q (D := D) J).FullSubcategory :=
  NatIso.ofComponents (fun Φ => ObjectProperty.isoMk
    (P := coefficientFamilyModels Q (D := D) J) (Functor.leftUnitor Φ.obj))
    (fun α => by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext j
      simp [coefficientFamilyReindexFunctor])

/-- Successive changes of indices agree with their composite through the native associator. -/
def coefficientFamilyReindexCompIso (U : J' ⥤ J) (V : J'' ⥤ J') :
    Q.coefficientFamilyReindexFunctor U ⋙ Q.coefficientFamilyReindexFunctor V ≅
      Q.coefficientFamilyReindexFunctor (V ⋙ U) :=
  NatIso.ofComponents
    (fun Φ => ObjectProperty.isoMk
      (P := coefficientFamilyModels Q (D := D) J'') (Functor.associator V U Φ.obj).symm)
    (fun α => by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext j
      simp [coefficientFamilyReindexFunctor])

/-- The spectral-sequence diagram commutes with reindexing, including its coefficient maps. -/
def coefficientSpectralSequenceFamilyReindexIso (U : J' ⥤ J) :
    Q.coefficientFamilyReindexFunctor U ⋙ Q.coefficientSpectralSequenceFamilyFunctor ≅
      Q.coefficientSpectralSequenceFamilyFunctor ⋙
        (Functor.whiskeringLeft J' J
          (SpectralSequence D (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1)).obj U :=
  NatIso.ofComponents (fun Φ => Iso.refl _)
    (fun α => by
      apply NatTrans.ext
      funext j
      simp [coefficientFamilyReindexFunctor, coefficientSpectralSequenceFamilyFunctor,
        coefficientFamilyLiftFunctor])

@[simp]
theorem coefficientSpectralSequenceFamilyReindexIso_hom_app_app (U : J' ⥤ J)
    (Φ : (coefficientFamilyModels Q (D := D) J).FullSubcategory) (j : J') :
    ((Q.coefficientSpectralSequenceFamilyReindexIso U).hom.app Φ).app j =
      𝟙 ((Q.coefficientSpectralSequenceFamilyFunctor.obj Φ).obj (U.obj j)) := rfl

/-- A family isomorphism gives an isomorphism of whole spectral-sequence diagrams;
only the source family is required to have mapped totals. -/
def coefficientSpectralSequenceFamilyIso {Φ Ψ : J ⥤ (C ⥤+ D)}
    (hΦ : coefficientFamilyModels Q (D := D) J Φ) (e : Φ ≅ Ψ) :
    Q.coefficientSpectralSequenceFamilyFunctor.obj ⟨Φ, hΦ⟩ ≅
      Q.coefficientSpectralSequenceFamilyFunctor.obj
        ⟨Ψ, (coefficientFamilyModels Q (D := D) J).prop_of_iso e hΦ⟩ :=
  Q.coefficientSpectralSequenceFamilyFunctor.mapIso
    (ObjectProperty.isoMk (P := coefficientFamilyModels Q (D := D) J) e)

variable [HasInjectiveResolutions C]

/-- The ordinary CE second-page comparison is natural in the entire coefficient diagram. -/
def secondPageCoefficientFamilyNatIso (p : ℕ) (q : ℤ) :
    Q.coefficientFamilyLiftFunctor ⋙
        (Functor.whiskeringRight J (coefficientModels Q (D := D)).FullSubcategory D).obj
          (Q.secondPageCoefficientFunctor p q) ≅
      Q.coefficientFamilyLiftFunctor ⋙
        (Functor.whiskeringRight J (coefficientModels Q (D := D)).FullSubcategory D).obj
          (Q.ordinaryCoefficientFunctor p q) :=
  Functor.isoWhiskerLeft Q.coefficientFamilyLiftFunctor
    ((Functor.whiskeringRight J (coefficientModels Q (D := D)).FullSubcategory D).mapIso
      (Q.secondPageCoefficientNatIso p q))

@[simp]
theorem secondPageCoefficientFamilyNatIso_hom_app_app (p : ℕ) (q : ℤ)
    (Φ : (coefficientFamilyModels Q (D := D) J).FullSubcategory) (j : J) :
    ((Q.secondPageCoefficientFamilyNatIso p q).hom.app Φ).app j =
      (Q.secondFamilyPageTwoDerivedIso (Φ.obj.obj j).obj p q).hom := rfl

@[simp]
theorem secondPageCoefficientFamilyNatIso_reindex_hom_app_app (U : J' ⥤ J)
    (p : ℕ) (q : ℤ) (Φ : (coefficientFamilyModels Q (D := D) J).FullSubcategory) (j : J') :
    ((Q.secondPageCoefficientFamilyNatIso p q).hom.app
        ((Q.coefficientFamilyReindexFunctor U).obj Φ)).app j =
      ((Q.secondPageCoefficientFamilyNatIso p q).hom.app Φ).app (U.obj j) := rfl

end CochainComplex.InjectiveCartanEilenbergResolutionInt
