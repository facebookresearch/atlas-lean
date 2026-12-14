/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalBicomplexNaturality
public import MathlibExt.Algebra.Homology.PartialTotalRowHomologyNaturality
public import MathlibExt.Algebra.Homology.PartialTotalSecondPageOfShapes
public import MathlibExt.Algebra.Homology.PartialTotalAdjacentCore
public import MathlibExt.Algebra.Homology.SpectralObjectPageMapNaturality

/-!
# Naturality of the actual first-page row coordinates

The actual completed-diagram map intertwines the original core-interval and
filtration-step coordinates. The native mapping-cone map then preserves the
original short-complex quotient, and the existing extension comparison
preserves row homology. These equations prove naturality of the original
first-page row isomorphism and its unit-normalized vertical-homology form.

All maps come from the bicomplex morphism and Main's actual mapping-cone
spectral-object morphism. The signed-row unit is the existing `ε(p)^q`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The actual completed-diagram map preserves a finite object chart after
the index equality used by the original core-interval construction. -/
@[reassoc]
theorem partialTotalEIntFiltrationNatTrans_indexObjIso
    (φ : K ⟶ L) (p : ℕ) {i : EInt} (hi : i = ((p : ℤ) : EInt)) :
    (partialTotalEIntFiltrationNatTrans φ).app i ≫
        (eqToIso (congrArg L.partialTotalEIntFiltration.obj hi) ≪≫
          L.partialTotalEIntFiltrationObjIso p).hom =
      (eqToIso (congrArg K.partialTotalEIntFiltration.obj hi) ≪≫
          K.partialTotalEIntFiltrationObjIso p).hom ≫ K.partialTotalHom φ p := by
  have hFinite : (partialTotalEIntFiltrationNatTrans φ).app ((p : ℤ) : EInt) ≫
      (L.partialTotalEIntFiltrationObjIso p).hom =
    (K.partialTotalEIntFiltrationObjIso p).hom ≫ K.partialTotalHom φ p := by
    simpa only [partialTotalEIntFiltrationNatTrans, partialTotalEIntFiltrationObjIso,
      Functor.nonnegativeEIntExtensionNatTrans_app_coe, Int.toNat_natCast] using
      Functor.nonnegativeIntExtensionNatTrans_app_comp_objIso_hom
        (partialTotalFunctorMap φ) (p : ℤ) (Int.natCast_nonneg p)
  have hCast : (partialTotalEIntFiltrationNatTrans φ).app i ≫
      eqToHom (congrArg L.partialTotalEIntFiltration.obj hi) =
    eqToHom (congrArg K.partialTotalEIntFiltration.obj hi) ≫
      (partialTotalEIntFiltrationNatTrans φ).app ((p : ℤ) : EInt) := by
    simpa only [eqToHom_map] using
      ((partialTotalEIntFiltrationNatTrans φ).naturality (eqToHom hi)).symm
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, hCast, Category.assoc]
  simpa only [Category.assoc] using
    (eqToHom (congrArg K.partialTotalEIntFiltration.obj hi) ≫= hFinite)

/-- The original upper endpoint chart is natural in a bicomplex map. -/
@[reassoc]
theorem partialTotalE₁UpperIso_hom_bicomplex_naturality (φ : K ⟶ L) (p q : ℕ) :
    (partialTotalEIntFiltrationNatTrans φ).app (core.i₂ (p, q)) ≫
        (L.partialTotalE₁UpperIso p q).hom =
      (K.partialTotalE₁UpperIso p q).hom ≫ K.partialTotalHom φ p :=
  partialTotalEIntFiltrationNatTrans_indexObjIso φ p (by simp)

/-- The original lower endpoint chart at a positive column is natural. -/
@[reassoc]
theorem partialTotalE₁LowerSuccIso_hom_bicomplex_naturality (φ : K ⟶ L) (m q : ℕ) :
    (partialTotalEIntFiltrationNatTrans φ).app (core.i₁ (m + 1, q)) ≫
        (L.partialTotalE₁LowerSuccIso m q).hom =
      (K.partialTotalE₁LowerSuccIso m q).hom ≫ K.partialTotalHom φ m :=
  partialTotalEIntFiltrationNatTrans_indexObjIso φ m (by simp)

/-- Naturality of component zero of the original core-to-step interval chart.
The zero-column case uses its actual zero lower endpoint. -/
@[reassoc]
theorem partialTotalE₁StepIso_hom_app_zero_bicomplex_naturality
    (φ : K ⟶ L) (p q : ℕ) :
    (partialTotalEIntFiltrationNatTrans φ).app (core.i₁ (p, q)) ≫
        ((L.partialTotalE₁StepIso p q).app 0).hom =
      ((K.partialTotalE₁StepIso p q).app 0).hom ≫
        (partialTotalStepShortComplexMap φ p).τ₁ := by
  cases p with
  | zero => exact (K.isZero_partialTotalE₁LowerZero q).eq_of_src _ _
  | succ m => exact partialTotalE₁LowerSuccIso_hom_bicomplex_naturality φ m q

/-- Naturality of component one of the original core-to-step interval chart. -/
@[reassoc]
theorem partialTotalE₁StepIso_hom_app_one_bicomplex_naturality
    (φ : K ⟶ L) (p q : ℕ) :
    (partialTotalEIntFiltrationNatTrans φ).app (core.i₂ (p, q)) ≫
        ((L.partialTotalE₁StepIso p q).app 1).hom =
      ((K.partialTotalE₁StepIso p q).app 1).hom ≫
        (partialTotalStepShortComplexMap φ p).τ₂ := by
  cases p <;> exact partialTotalE₁UpperIso_hom_bicomplex_naturality φ _ q

/-- Extend the original short-complex map of filtration steps by the native
short-complex functor, retaining its three actual components. -/
abbrev partialTotalStepCochainShortComplexMap (φ : K ⟶ L) (p : ℕ) :
    K.partialTotalStepCochainShortComplex p ⟶ L.partialTotalStepCochainShortComplex p :=
  ((ComplexShape.embeddingDownNat.extendFunctor C).mapShortComplex).map
    (partialTotalStepShortComplexMap φ p)

/-- Cochain naturality of the original core-to-step lower endpoint. -/
@[reassoc]
theorem partialTotalE₁CochainStepIso_hom_app_zero_bicomplex_naturality
    (φ : K ⟶ L) (p q : ℕ) :
    (partialTotalCochainFiltrationNatTrans φ).app (core.i₁ (p, q)) ≫
        ((L.partialTotalE₁CochainStepIso p q).app 0).hom =
      ((K.partialTotalE₁CochainStepIso p q).app 0).hom ≫
        (partialTotalStepCochainShortComplexMap φ p).τ₁ := by
  let E := ComplexShape.embeddingDownNat.extendFunctor C
  have h := congrArg E.map (partialTotalE₁StepIso_hom_app_zero_bicomplex_naturality φ p q)
  rw [K.partialTotalE₁CochainStepIso_app_zero, L.partialTotalE₁CochainStepIso_app_zero]
  simpa only [Functor.map_comp, Functor.mapIso_hom] using h

/-- Cochain naturality of the original core-to-step upper endpoint. -/
@[reassoc]
theorem partialTotalE₁CochainStepIso_hom_app_one_bicomplex_naturality
    (φ : K ⟶ L) (p q : ℕ) :
    (partialTotalCochainFiltrationNatTrans φ).app (core.i₂ (p, q)) ≫
        ((L.partialTotalE₁CochainStepIso p q).app 1).hom =
      ((K.partialTotalE₁CochainStepIso p q).app 1).hom ≫
        (partialTotalStepCochainShortComplexMap φ p).τ₂ := by
  let E := ComplexShape.embeddingDownNat.extendFunctor C
  have h := congrArg E.map (partialTotalE₁StepIso_hom_app_one_bicomplex_naturality φ p q)
  rw [K.partialTotalE₁CochainStepIso_app_one, L.partialTotalE₁CochainStepIso_app_one]
  simpa only [Functor.map_comp, Functor.mapIso_hom] using h

/-- The original step's third-object coordinate preserves its actual row map. -/
@[reassoc]
theorem partialTotalStepCochainX₃Iso_hom_bicomplex_naturality (φ : K ⟶ L) (p : ℕ) :
    (partialTotalStepCochainShortComplexMap φ p).τ₃ ≫
        (L.partialTotalStepCochainX₃Iso p).hom =
      (K.partialTotalStepCochainX₃Iso p).hom ≫
        HomologicalComplex.extendMap (totalRowMap φ p) ComplexShape.embeddingDownNat := by
  let E := ComplexShape.embeddingDownNat.extendFunctor C
  cases p <;>
    change E.map (totalRowMap φ _) ≫ E.map (𝟙 _) =
      E.map (𝟙 _) ≫ E.map (totalRowMap φ _)
  all_goals simp only [Functor.map_id, Category.id_comp, Category.comp_id]

/-- The native interval-cone map intertwines the original core-to-step cone
coordinates. This uses their two proved endpoint squares. -/
@[reassoc]
theorem partialTotalE₁CochainStepIso_mappingCone_naturality (φ : K ⟶ L) (p q : ℕ) :
    (horizontalCompleteFiltrationMappingConeNatTrans φ).app
        (mk₁ (homOfLE (core.le₁₂ (p, q)))) ≫
      ((HomotopyCategory.composableArrowsFunctor C).mapIso
        (L.partialTotalE₁CochainStepIso p q)).hom =
    ((HomotopyCategory.composableArrowsFunctor C).mapIso
      (K.partialTotalE₁CochainStepIso p q)).hom ≫
      CochainComplex.mappingCone.map
        (K.partialTotalStepCochainShortComplex p).f
        (L.partialTotalStepCochainShortComplex p).f
        (partialTotalStepCochainShortComplexMap φ p).τ₁
        (partialTotalStepCochainShortComplexMap φ p).τ₂
        (partialTotalStepCochainShortComplexMap φ p).comm₁₂.symm := by
  rw [partialTotalMappingConeNatTrans_app]
  dsimp only [Functor.mapIso_hom, HomotopyCategory.composableArrowsFunctor]
  rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  congr 1
  · exact partialTotalE₁CochainStepIso_hom_app_zero_bicomplex_naturality φ p q
  · exact partialTotalE₁CochainStepIso_hom_app_one_bicomplex_naturality φ p q

set_option backward.isDefEq.respectTransparency false in
/-- The spectral interval's original signed-row homology reader is natural
through the actual cone map and the actual short-complex quotient map. -/
@[reassoc]
theorem partialTotalSpectralObjectHStepRowIso_hom_naturality (φ : K ⟶ L) (p q : ℕ) :
    ((horizontalCompleteFiltrationSpectralObjectMap φ).hom (core.deg (p, q))).app
        (mk₁ (homOfLE (core.le₁₂ (p, q)))) ≫
      (L.partialTotalSpectralObjectHStepIso p q).hom ≫
        (L.partialTotalStepE₁HomologyIso p q).hom =
    (K.partialTotalSpectralObjectHStepIso p q).hom ≫
      (K.partialTotalStepE₁HomologyIso p q).hom ≫
        HomologicalComplex.homologyMap (totalRowMap φ p) (p + q) := by
  let n := core.deg (p, q)
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  let σ := partialTotalStepCochainShortComplexMap φ p
  let stepMap := CochainComplex.mappingCone.map
    (K.partialTotalStepCochainShortComplex p).f (L.partialTotalStepCochainShortComplex p).f
    σ.τ₁ σ.τ₂ σ.comm₁₂.symm
  have hH := partialTotalSpectralObjectMap_hom_comp_HObjIso φ n (core.le₁₂ (p, q))
  have hCone := congrArg H.map (partialTotalE₁CochainStepIso_mappingCone_naturality φ p q)
  have hDesc := congrArg H.map (CochainComplex.mappingCone.descShortComplex_naturality σ)
  have hRow := congrArg H.map (partialTotalStepCochainX₃Iso_hom_bicomplex_naturality φ p)
  simp only [Functor.map_comp] at hCone hDesc hRow
  have hdeg : ComplexShape.embeddingDownNat.f (p + q) = n := by
    change -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ)
    omega
  have hExtend := HomologicalComplex.extendHomologyIso_hom_naturality
    (φ := totalRowMap φ p) (e := ComplexShape.embeddingDownNat)
    (j := p + q) (j' := n) hdeg
  dsimp only [partialTotalSpectralObjectHStepIso, partialTotalStepE₁HomologyIso, Iso.trans_hom]
  rw [reassoc_of% hH, reassoc_of% hCone, reassoc_of% hDesc, reassoc_of% hRow]
  simpa only [H, n, σ, stepMap, Category.assoc] using
    (((K.partialTotalSpectralObjectHObjIso n (core.le₁₂ (p, q))).hom ≫
      H.map ((HomotopyCategory.composableArrowsFunctor C).mapIso
        (K.partialTotalE₁CochainStepIso p q)).hom ≫
      H.map (CochainComplex.mappingCone.descShortComplex
        (K.partialTotalStepCochainShortComplex p)) ≫
      H.map (K.partialTotalStepCochainX₃Iso p).hom) ≫= hExtend)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Main's actual first-page map preserves the original signed-row coordinate. -/
@[reassoc]
theorem partialTotalSpectralSequenceFirstPageRowIso_hom_bicomplex_naturality
    (φ : K ⟶ L) (p q : ℕ) :
    ((horizontalCompleteFiltrationSpectralObjectMap φ).spectralSequencePageMap core 1
        (by omega)).f (p, q) ≫ (L.partialTotalSpectralSequenceFirstPageRowIso p q).hom =
      (K.partialTotalSpectralSequenceFirstPageRowIso p q).hom ≫
        HomologicalComplex.homologyMap (totalRowMap φ p) (p + q) := by
  let Ω := horizontalCompleteFiltrationSpectralObjectMap φ
  have hPage :=
    CategoryTheory.Abelian.SpectralObject.Hom.pageMapComponent_spectralSequenceFirstPageXIso_hom
      Ω core (p, q)
      (core.i₁ (p, q)) (core.i₂ (p, q)) rfl rfl
      (core.deg (p, q) - 1) (core.deg (p, q)) (core.deg (p, q) + 1) rfl (by omega) rfl
  have hRow := partialTotalSpectralObjectHStepRowIso_hom_naturality φ p q
  let rL := (L.partialTotalSpectralObjectHStepIso p q).hom ≫
    (L.partialTotalStepE₁HomologyIso p q).hom
  have hPageRow :
      (Ω.spectralSequencePageMap core 1 (by omega)).f (p, q) ≫
        (L.partialTotalSpectralObject.spectralSequenceFirstPageXIso core (p, q)
          (core.i₁ (p, q)) (core.i₂ (p, q)) rfl rfl (core.deg (p, q)) rfl).hom ≫ rL =
      (K.partialTotalSpectralObject.spectralSequenceFirstPageXIso core (p, q)
        (core.i₁ (p, q)) (core.i₂ (p, q)) rfl rfl (core.deg (p, q)) rfl).hom ≫
        ((Ω.hom (core.deg (p, q))).app (mk₁ (homOfLE (core.le₁₂ (p, q)))) ≫ rL) := by
    simpa only [Ω, Category.assoc, CategoryTheory.Abelian.SpectralObject.Hom.spectralSequencePageMap,
      CategoryTheory.Abelian.SpectralObject.Hom.pageMap] using hPage =≫ rL
  simpa only [rL, Ω, partialTotalSpectralSequenceFirstPageRowIso, Iso.trans_hom,
    Category.assoc] using hPageRow.trans
      ((K.partialTotalSpectralObject.spectralSequenceFirstPageXIso core (p, q)
        (core.i₁ (p, q)) (core.i₂ (p, q)) rfl rfl (core.deg (p, q)) rfl).hom ≫= hRow)

/-- The actual first-page map preserves the unit-normalized vertical-homology
coordinate. The two original signed-row units have the same `p,q`. -/
@[reassoc]
theorem partialTotalFirstPageVerticalHomologyIso_hom_bicomplex_naturality
    (φ : K ⟶ L) (p q : ℕ) :
    ((horizontalCompleteFiltrationSpectralObjectMap φ).spectralSequencePageMap core 1
        (by omega)).f (p, q) ≫ (L.partialTotalFirstPageVerticalHomologyIso p q).hom =
      (K.partialTotalFirstPageVerticalHomologyIso p q).hom ≫
        HomologicalComplex.homologyMap (φ.f p) q := by
  rw [L.partialTotalFirstPageVerticalHomologyIso_hom,
    K.partialTotalFirstPageVerticalHomologyIso_hom]
  simp only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp]
  rw [partialTotalSpectralSequenceFirstPageRowIso_hom_bicomplex_naturality_assoc,
    totalRowHomologyIso_hom_naturality]

end HomologicalComplex₂
