/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.NonnegativeEIntExtensionNaturality
public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationSpectralNaturality
public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationFiniteComparison

/-!
# Actual partial-total diagram maps and their interval homology

A bicomplex morphism gives the original natural partial-total map and the
original total map. Their native augmentation square extends by the generic
cocone-morphism construction to a map of the original `EInt` diagrams.

These components agree with Main's complete-filtration maps, so the existing
mapping-cone spectral-object morphism is retained. Its interval homology map
commutes with the original mapping-cone homology coordinates in every integer
degree. No spectral map is defined by conjugating a comparison isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open scoped ZeroObject

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- Extend the actual partial-total morphism and its total morphism to the
original completed diagrams, using their native cocone compatibility. -/
def partialTotalEIntFiltrationNatTrans (φ : K ⟶ L) :
    K.partialTotalEIntFiltration ⟶ L.partialTotalEIntFiltration :=
  Functor.nonnegativeEIntExtensionNatTrans K.partialTotalToTotal L.partialTotalToTotal
    (partialTotalFunctorMap φ) (total.map φ (ComplexShape.down ℕ))
    (fun p ↦ K.partialTotalHom_ι_naturality φ p)

/-- The top component is the original total map. -/
@[simp]
theorem partialTotalEIntFiltrationNatTrans_app_top (φ : K ⟶ L) :
    (partialTotalEIntFiltrationNatTrans φ).app ⊤ =
      total.map φ (ComplexShape.down ℕ) := rfl

/-- The bottom component is the identity of the original zero complex. -/
@[simp]
theorem partialTotalEIntFiltrationNatTrans_app_bot (φ : K ⟶ L) :
    (partialTotalEIntFiltrationNatTrans φ).app ⊥ = 𝟙 (0 : ChainComplex C ℕ) := rfl

/-- A finite nonnegative component is the original partial-total map in the
existing integer-extension coordinates. -/
theorem partialTotalEIntFiltrationNatTrans_app_nonneg (φ : K ⟶ L)
    (a : ℤ) (ha : 0 ≤ a) :
    (partialTotalEIntFiltrationNatTrans φ).app (a : EInt) =
      (Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).hom ≫
        K.partialTotalHom φ a.toNat ≫
          (Functor.nonnegativeIntObjIso L.partialTotalFunctor a ha).inv :=
  Functor.nonnegativeIntExtensionHom_of_nonneg (partialTotalFunctorMap φ) a ha

/-- A negative finite component is the map between the original zero stages. -/
theorem partialTotalEIntFiltrationNatTrans_app_neg (φ : K ⟶ L)
    (a : ℤ) (ha : a < 0) :
    (partialTotalEIntFiltrationNatTrans φ).app (a : EInt) = 0 :=
  Functor.nonnegativeIntExtensionHom_of_neg (partialTotalFunctorMap φ) a ha

/-- The completed diagram map preserves the actual stage inclusions into the
same original total complexes. This is its finite-to-top naturality law. -/
@[reassoc]
theorem partialTotalEIntFiltrationNatTrans_toTotal (φ : K ⟶ L) (i : EInt) :
    (partialTotalEIntFiltrationNatTrans φ).app i ≫ partialTotalEIntFiltrationι L i =
      partialTotalEIntFiltrationι K i ≫ total.map φ (ComplexShape.down ℕ) := by
  have h := (partialTotalEIntFiltrationNatTrans φ).naturality
    (homOfLE (show i ≤ (⊤ : EInt) from le_top))
  simpa only [partialTotalEIntFiltrationι, eqToIso.hom, eqToHom_refl,
    Category.comp_id, partialTotalEIntFiltrationNatTrans_app_top] using h.symm

/-- The generic cocone construction retains Main's existing completed-stage
map. Equality follows from their original squares and the monic inclusion. -/
theorem partialTotalEIntFiltrationNatTrans_app_eq_completeMap
    (φ : K ⟶ L) (i : EInt) :
    (partialTotalEIntFiltrationNatTrans φ).app i =
      horizontalCompleteFilteredTotalComplexMapOfBicomplex φ i := by
  apply (cancel_mono (partialTotalEIntFiltrationι L i)).1
  rw [partialTotalEIntFiltrationNatTrans_toTotal,
    horizontalCompleteFilteredTotalComplexMapOfBicomplex_toTotal]

/-- The entire completed diagram transformation agrees with the existing
filtered-object transformation, on the original chosen stage complexes. -/
theorem partialTotalEIntFiltrationNatTrans_eq_completeNatTrans (φ : K ⟶ L) :
    partialTotalEIntFiltrationNatTrans φ =
      (horizontalCompleteTotalFilteredObjectMap φ).natTrans := by
  apply NatTrans.ext
  funext i
  exact partialTotalEIntFiltrationNatTrans_app_eq_completeMap φ i

/-- Regrade the actual completed diagram map from chain degree `n` to
cochain degree `-n` by the existing extension functor. -/
def partialTotalCochainFiltrationNatTrans (φ : K ⟶ L) :
    K.partialTotalCochainFiltration ⟶ L.partialTotalCochainFiltration :=
  Functor.whiskerRight (partialTotalEIntFiltrationNatTrans φ)
    (ComplexShape.embeddingDownNat.extendFunctor C)

/-- The cochain component is the extension of the original completed-stage map. -/
@[simp]
theorem partialTotalCochainFiltrationNatTrans_app (φ : K ⟶ L) (i : EInt) :
    (partialTotalCochainFiltrationNatTrans φ).app i =
      HomologicalComplex.extendMap
        ((partialTotalEIntFiltrationNatTrans φ).app i) ComplexShape.embeddingDownNat := rfl

/-- The new cocone construction preserves the existing cochain diagram map
used by Main's mapping-cone spectral-object morphism. -/
theorem partialTotalCochainFiltrationNatTrans_eq_completeNatTrans (φ : K ⟶ L) :
    partialTotalCochainFiltrationNatTrans φ =
      horizontalCompleteFiltrationCochainDiagramNatTrans φ := by
  apply NatTrans.ext
  funext i
  change HomologicalComplex.extendMap
      ((partialTotalEIntFiltrationNatTrans φ).app i) ComplexShape.embeddingDownNat =
    HomologicalComplex.extendMap
      (horizontalCompleteFilteredTotalComplexMapOfBicomplex φ i)
      ComplexShape.embeddingDownNat
  rw [partialTotalEIntFiltrationNatTrans_app_eq_completeMap]

/-- Main's original interval map is the mapping-cone map of the completed
cocone morphism just constructed, with the same two endpoints and square. -/
theorem partialTotalMappingConeNatTrans_app (φ : K ⟶ L)
    {i j : EInt} (h : i ≤ j) :
    (horizontalCompleteFiltrationMappingConeNatTrans φ).app (mk₁ (homOfLE h)) =
      CochainComplex.mappingCone.map
        (K.partialTotalCochainFiltration.map (homOfLE h))
        (L.partialTotalCochainFiltration.map (homOfLE h))
        ((partialTotalCochainFiltrationNatTrans φ).app i)
        ((partialTotalCochainFiltrationNatTrans φ).app j)
        ((partialTotalCochainFiltrationNatTrans φ).naturality (homOfLE h)) := by
  simpa only [partialTotalCochainFiltrationNatTrans_eq_completeNatTrans] using
    horizontalCompleteFiltrationMappingConeNatTrans_app φ (mk₁ (homOfLE h))

set_option backward.isDefEq.respectTransparency false in
/-- The actual spectral-object map preserves the original mapping-cone
homology chart, in every integer degree and every completed interval. -/
@[reassoc]
theorem partialTotalSpectralObjectMap_hom_comp_HObjIso (φ : K ⟶ L)
    (n : ℤ) {i j : EInt} (h : i ≤ j) :
    ((horizontalCompleteFiltrationSpectralObjectMap φ).hom n).app
        (mk₁ (homOfLE h)) ≫ (L.partialTotalSpectralObjectHObjIso n h).hom =
      (K.partialTotalSpectralObjectHObjIso n h).hom ≫
        HomologicalComplex.homologyMap
          ((horizontalCompleteFiltrationMappingConeNatTrans φ).app
            (mk₁ (homOfLE h))) n := by
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map
        ((horizontalCompleteFiltrationMappingConeNatTrans φ).app (mk₁ (homOfLE h))) ≫
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app _ =
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app _ ≫
      HomologicalComplex.homologyMap
        ((horizontalCompleteFiltrationMappingConeNatTrans φ).app (mk₁ (homOfLE h))) n
  exact (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality _

/-- The same interval law, read directly through the two original cochain
stage maps of the bicomplex morphism. -/
@[reassoc]
theorem partialTotalSpectralObjectMap_hom_mappingCone (φ : K ⟶ L)
    (n : ℤ) {i j : EInt} (h : i ≤ j) :
    ((horizontalCompleteFiltrationSpectralObjectMap φ).hom n).app
        (mk₁ (homOfLE h)) ≫ (L.partialTotalSpectralObjectHObjIso n h).hom =
      (K.partialTotalSpectralObjectHObjIso n h).hom ≫
        HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.map
            (K.partialTotalCochainFiltration.map (homOfLE h))
            (L.partialTotalCochainFiltration.map (homOfLE h))
            ((partialTotalCochainFiltrationNatTrans φ).app i)
            ((partialTotalCochainFiltrationNatTrans φ).app j)
            ((partialTotalCochainFiltrationNatTrans φ).naturality (homOfLE h))) n := by
  rw [partialTotalSpectralObjectMap_hom_comp_HObjIso, partialTotalMappingConeNatTrans_app]

end HomologicalComplex₂
