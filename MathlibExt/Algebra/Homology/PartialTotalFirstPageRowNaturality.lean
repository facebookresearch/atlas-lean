/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalSpectralSequenceNaturality
public import MathlibExt.Algebra.Homology.PartialTotalFirstPage
public import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
public import MathlibExt.Algebra.Homology.PartialTotalHomologyCoordinates
public import MathlibExt.Algebra.Homology.SpectralObjectPageMapNaturality
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Naturality of first-page rows and interval homology
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

A bicomplex map preserves each partial-total filtration step and its row
quotient. The native mapping-cone map therefore commutes with the first-page
row comparison. Extension homology and removal of the row sign retain the
same component homology map. This proves the coefficient square for the
fixed-row complex used to compute the second page.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
local notation "E" => ComplexShape.embeddingDownNat.extendFunctor C
local notation "K" => HomotopyCategory.composableArrowsFunctor C

private lemma diagram_cast_naturality {F G : EInt ⥤ ChainComplex C ℕ}
    (η : F ⟶ G) {i j : EInt} (h : i = j) :
    η.app i ≫ eqToHom (congrArg G.obj h) =
      eqToHom (congrArg F.obj h) ≫ η.app j := by
  subst j
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Finite-stage coordinates retain the original partial-total map. -/
@[reassoc]
lemma partialTotalEIntFiltrationMap_app_finite_naturality (φ : B ⟶ B') (p : ℕ) :
    (partialTotalEIntFiltrationMap φ).app ((p : ℤ) : EInt) ≫
        (B'.partialTotalEIntFiltrationObjIso p).hom =
      (B.partialTotalEIntFiltrationObjIso p).hom ≫ B.partialTotalHom φ p := by
  change (Functor.nonnegativeIntObjIso B.partialTotalFunctor (p : ℤ) (by omega)).hom ≫
      (B.partialTotalFunctorMap φ).app (Int.toNat (p : ℤ)) ≫
        (Functor.nonnegativeIntObjIso B'.partialTotalFunctor (p : ℤ) (by omega)).inv ≫
          (Functor.nonnegativeIntObjIso B'.partialTotalFunctor (p : ℤ) (by omega)).hom = _
  simp only [Int.toNat_natCast, partialTotalFunctorMap_app, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private lemma upper_naturality (φ : B ⟶ B') (p q : ℕ) :
    (partialTotalEIntFiltrationMap φ).app ((core).i₂ (p, q)) ≫
        (B'.partialTotalE₁UpperIso p q).hom =
      (B.partialTotalE₁UpperIso p q).hom ≫ B.partialTotalHom φ p := by
  simp only [partialTotalE₁UpperIso, Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, diagram_cast_naturality, Category.assoc,
    partialTotalEIntFiltrationMap_app_finite_naturality]

private lemma lower_naturality (φ : B ⟶ B') (p q : ℕ) :
    (partialTotalEIntFiltrationMap φ).app ((core).i₁ (p + 1, q)) ≫
        (B'.partialTotalE₁LowerSuccIso p q).hom =
      (B.partialTotalE₁LowerSuccIso p q).hom ≫ B.partialTotalHom φ p := by
  simp only [partialTotalE₁LowerSuccIso, Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, diagram_cast_naturality, Category.assoc,
    partialTotalEIntFiltrationMap_app_finite_naturality]

/-- The same short-complex map acts on the extended cochain filtration step. -/
def partialTotalStepCochainShortComplexMap (φ : B ⟶ B') (p : ℕ) :
    B.partialTotalStepCochainShortComplex p ⟶ B'.partialTotalStepCochainShortComplex p :=
  E.mapShortComplex.map (partialTotalStepShortComplexMap φ p)

private def stepArrowMap (φ : B ⟶ B') (p : ℕ) :
    mk₁ (B.partialTotalStepCochainShortComplex p).f ⟶
      mk₁ (B'.partialTotalStepCochainShortComplex p).f :=
  homMk₁ (partialTotalStepCochainShortComplexMap φ p).τ₁
    (partialTotalStepCochainShortComplexMap φ p).τ₂
    (partialTotalStepCochainShortComplexMap φ p).comm₁₂.symm

private def intervalArrowMap (φ : B ⟶ B') {i j : EInt} (h : i ≤ j) :
    mk₁ (B.partialTotalCochainFiltration.map (homOfLE h)) ⟶
      mk₁ (B'.partialTotalCochainFiltration.map (homOfLE h)) :=
  (B.partialTotalCochainFiltration.mapComposableArrowsObjMk₁Iso (homOfLE h)).inv ≫
    Functor.whiskerLeft (mk₁ (homOfLE h)) (partialTotalCochainFiltrationMap φ) ≫
      (B'.partialTotalCochainFiltration.mapComposableArrowsObjMk₁Iso (homOfLE h)).hom

private lemma intervalArrowMap_app_zero (φ : B ⟶ B') {i j : EInt} (h : i ≤ j) :
    (intervalArrowMap φ h).app 0 = (partialTotalCochainFiltrationMap φ).app i := by
  change (𝟙 _ ≫ (partialTotalCochainFiltrationMap φ).app i ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

private lemma intervalArrowMap_app_one (φ : B ⟶ B') {i j : EInt} (h : i ≤ j) :
    (intervalArrowMap φ h).app 1 = (partialTotalCochainFiltrationMap φ).app j := by
  change (𝟙 _ ≫ (partialTotalCochainFiltrationMap φ).app j ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

private lemma cochainStepIso_hom_app_zero
    (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ)) (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).hom.app 0 =
      E.map ((B.partialTotalE₁StepIso p q).hom.app 0) := by
  change (𝟙 _ ≫ E.map ((B.partialTotalE₁StepIso p q).hom.app 0) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

private lemma cochainStepIso_hom_app_one
    (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ)) (p q : ℕ) :
    (B.partialTotalE₁CochainStepIso p q).hom.app 1 =
      E.map ((B.partialTotalE₁StepIso p q).hom.app 1) := by
  change (𝟙 _ ≫ E.map ((B.partialTotalE₁StepIso p q).hom.app 1) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The original interval map commutes with the uniform cochain-step coordinates. -/
@[reassoc]
lemma partialTotalE₁CochainStepIso_naturality (φ : B ⟶ B') (p q : ℕ) :
    intervalArrowMap φ ((core).le₁₂ (p, q)) ≫
        (B'.partialTotalE₁CochainStepIso p q).hom =
      (B.partialTotalE₁CochainStepIso p q).hom ≫ stepArrowMap φ p := by
  cases p with
  | zero =>
      apply NatTrans.ext
      intro i
      fin_cases i
      · exact (E.map_isZero (B.isZero_partialTotalE₁LowerZero q)).eq_of_src _ _
      · simp only [NatTrans.comp_app, intervalArrowMap_app_one, cochainStepIso_hom_app_one]
        change E.map ((partialTotalEIntFiltrationMap φ).app ((core).i₂ (0, q))) ≫
            E.map (B'.partialTotalE₁UpperIso 0 q).hom =
          E.map (B.partialTotalE₁UpperIso 0 q).hom ≫ E.map (B.partialTotalHom φ 0)
        simpa only [E.map_comp] using congrArg E.map (upper_naturality φ 0 q)
  | succ p =>
      apply NatTrans.ext
      intro i
      fin_cases i
      · simp only [NatTrans.comp_app, intervalArrowMap_app_zero, cochainStepIso_hom_app_zero]
        change E.map ((partialTotalEIntFiltrationMap φ).app ((core).i₁ (p + 1, q))) ≫
            E.map (B'.partialTotalE₁LowerSuccIso p q).hom =
          E.map (B.partialTotalE₁LowerSuccIso p q).hom ≫ E.map (B.partialTotalHom φ p)
        simpa only [E.map_comp] using congrArg E.map (lower_naturality φ p q)
      · simp only [NatTrans.comp_app, intervalArrowMap_app_one, cochainStepIso_hom_app_one]
        change E.map ((partialTotalEIntFiltrationMap φ).app ((core).i₂ (p + 1, q))) ≫
            E.map (B'.partialTotalE₁UpperIso (p + 1) q).hom =
          E.map (B.partialTotalE₁UpperIso (p + 1) q).hom ≫
            E.map (B.partialTotalHom φ (p + 1))
        simpa only [E.map_comp] using congrArg E.map (upper_naturality φ (p + 1) q)

private lemma intervalArrowMap_coneMap (φ : B ⟶ B') {i j : EInt} (h : i ≤ j) :
    K.map (intervalArrowMap φ h) =
      CochainComplex.mappingCone.map
        (B.partialTotalCochainFiltration.map (homOfLE h))
        (B'.partialTotalCochainFiltration.map (homOfLE h))
        ((partialTotalCochainFiltrationMap φ).app i)
        ((partialTotalCochainFiltrationMap φ).app j)
        ((partialTotalCochainFiltrationMap φ).naturality (homOfLE h)) := by
  change CochainComplex.mappingCone.map _ _ ((intervalArrowMap φ h).app 0)
      ((intervalArrowMap φ h).app 1) _ = _
  rw [intervalArrowMap_app_zero, intervalArrowMap_app_one]

set_option backward.isDefEq.respectTransparency false in
/-- Mapping-cone homology coordinates preserve the original map of cochain diagrams. -/
@[reassoc]
lemma partialTotalSpectralObjectHObjIso_bicomplex_naturality
    (φ : B ⟶ B') (n : ℤ) {i j : EInt} (h : i ≤ j) :
    ((partialTotalSpectralObjectMap φ).hom n).app (mk₁ (homOfLE h)) ≫
        (B'.partialTotalSpectralObjectHObjIso n h).hom =
      (B.partialTotalSpectralObjectHObjIso n h).hom ≫
        HomologicalComplex.homologyMap (K.map (intervalArrowMap φ h)) n := by
  rw [intervalArrowMap_coneMap]
  let m := CochainComplex.mappingCone.map
    (B.partialTotalCochainFiltration.map (homOfLE h))
    (B'.partialTotalCochainFiltration.map (homOfLE h))
    ((partialTotalCochainFiltrationMap φ).app i) ((partialTotalCochainFiltrationMap φ).app j)
    ((partialTotalCochainFiltrationMap φ).naturality (homOfLE h))
  change (HomotopyCategory.quotient C (.up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (.up ℤ) n).map m ≫
        (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.app _ =
      (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.app _ ≫
        HomologicalComplex.homologyMap m n
  simpa only [HomologicalComplex.homologyFunctor_map] using
    (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.naturality m

/-- The first-page interval comparison retains the map on the actual filtration step. -/
@[reassoc]
lemma partialTotalSpectralObjectHStepIso_naturality (φ : B ⟶ B') (p q : ℕ) :
    ((partialTotalSpectralObjectMap φ).hom ((core).deg (p, q))).app
        (mk₁ (homOfLE ((core).le₁₂ (p, q)))) ≫
        (B'.partialTotalSpectralObjectHStepIso p q).hom =
      (B.partialTotalSpectralObjectHStepIso p q).hom ≫
        HomologicalComplex.homologyMap (K.map (stepArrowMap φ p)) ((core).deg (p, q)) := by
  have h := congrArg (fun a => HomologicalComplex.homologyMap (K.map a) ((core).deg (p, q)))
    (partialTotalE₁CochainStepIso_naturality φ p q)
  have h' :
      HomologicalComplex.homologyMap (K.map (intervalArrowMap φ ((core).le₁₂ (p, q))))
          ((core).deg (p, q)) ≫
          HomologicalComplex.homologyMap (K.map (B'.partialTotalE₁CochainStepIso p q).hom)
            ((core).deg (p, q)) =
        HomologicalComplex.homologyMap (K.map (B.partialTotalE₁CochainStepIso p q).hom)
            ((core).deg (p, q)) ≫
          HomologicalComplex.homologyMap (K.map (stepArrowMap φ p)) ((core).deg (p, q)) := by
    simpa only [K.map_comp, HomologicalComplex.homologyMap_comp] using h
  simp only [partialTotalSpectralObjectHStepIso, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom]
  rw [← Category.assoc, partialTotalSpectralObjectHObjIso_bicomplex_naturality,
    Category.assoc, h']
  simp only [Category.assoc]

private lemma stepX₃_naturality (φ : B ⟶ B') (p : ℕ) :
    (partialTotalStepCochainShortComplexMap φ p).τ₃ ≫
        (B'.partialTotalStepCochainX₃Iso p).hom =
      (B.partialTotalStepCochainX₃Iso p).hom ≫ E.map (totalRowMap φ p) := by
  cases p <;>
    change E.map (totalRowMap φ _) ≫ 𝟙 _ = 𝟙 _ ≫ E.map (totalRowMap φ _)
  all_goals simp only [Category.comp_id, Category.id_comp]

/-- The quotient comparison of a filtration step preserves its actual row map. -/
@[reassoc]
lemma partialTotalStepE₁HomologyIso_naturality (φ : B ⟶ B') (p q : ℕ) :
    HomologicalComplex.homologyMap (K.map (stepArrowMap φ p)) ((core).deg (p, q)) ≫
        (B'.partialTotalStepE₁HomologyIso p q).hom =
      (B.partialTotalStepE₁HomologyIso p q).hom ≫
        HomologicalComplex.homologyMap (totalRowMap φ p) (p + q) := by
  let γ := partialTotalStepCochainShortComplexMap φ p
  let n := (core).deg (p, q)
  have hdesc := congrArg (fun a => HomologicalComplex.homologyMap a n)
    (CochainComplex.mappingCone.map_descShortComplex _ _ γ)
  have hx := congrArg (fun a => HomologicalComplex.homologyMap a n)
    (stepX₃_naturality φ p)
  have he := HomologicalComplex.extendHomologyIso_hom_naturality
    (φ := totalRowMap φ p) (e := ComplexShape.embeddingDownNat)
    (j := p + q) (j' := n) (hj' := by
      change -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ)
      omega)
  simp only [HomologicalComplex.homologyMap_comp] at hdesc hx
  simp only [partialTotalStepE₁HomologyIso, Iso.trans_hom, asIso_hom,
    HomologicalComplex.homologyMapIso_hom]
  rw [← Category.assoc, hdesc, Category.assoc, ← Category.assoc
    (HomologicalComplex.homologyMap γ.τ₃ n), hx, Category.assoc, he]
  simp only [Category.assoc]

/-- A first-page component map is the homology map of the original row. -/
@[reassoc]
lemma partialTotalSpectralSequenceFirstPageRowIso_naturality (φ : B ⟶ B') (p q : ℕ) :
    ((partialTotalSpectralSequenceMap φ).hom 1).f (p, q) ≫
        (B'.partialTotalSpectralSequenceFirstPageRowIso p q).hom =
      (B.partialTotalSpectralSequenceFirstPageRowIso p q).hom ≫
        HomologicalComplex.homologyMap (totalRowMap φ p) (p + q) := by
  have h := (partialTotalSpectralObjectMap φ).
    pageMapComponent_spectralSequenceFirstPageXIso_hom core (p, q)
      ((core).i₁ (p, q)) ((core).i₂ (p, q)) rfl rfl
      ((core).deg (p, q) - 1) ((core).deg (p, q)) ((core).deg (p, q) + 1) rfl
  simp only [partialTotalSpectralSequenceFirstPageRowIso, Iso.trans_hom]
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc
    (((partialTotalSpectralObjectMap φ).hom ((core).deg (p, q))).app _),
    partialTotalSpectralObjectHStepIso_naturality, Category.assoc,
    partialTotalStepE₁HomologyIso_naturality]
  simp only [Category.assoc]

/-- Removal of the vertical row sign preserves every component map. -/
@[reassoc]
lemma signedRowIso_naturality (φ : B ⟶ B') (p : ℕ) :
    signedRowMap φ p ≫ (B'.signedRowIso p).hom =
      (B.signedRowIso p).hom ≫ φ.f p := by
  ext q
  simp only [HomologicalComplex.comp_f, signedRowMap, signedRowIso_hom_f,
    Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, Category.comp_id]

/-- Shifted row homology keeps the original row coefficient map. -/
@[reassoc]
lemma totalRowHomologyIso_naturality (φ : B ⟶ B') (p q : ℕ) :
    HomologicalComplex.homologyMap (totalRowMap φ p) (p + q) ≫
        (B'.totalRowHomologyIso p q).hom =
      (B.totalRowHomologyIso p q).hom ≫ HomologicalComplex.homologyMap (φ.f p) q := by
  have h := congrArg (fun a => HomologicalComplex.homologyMap a q)
    (signedRowIso_naturality φ p)
  simp only [HomologicalComplex.homologyMap_comp] at h
  simp only [totalRowHomologyIso, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom]
  rw [← Category.assoc, HomologicalComplex.extendHomologyIso_hom_naturality,
    Category.assoc, h]
  simp only [Category.assoc]

end HomologicalComplex₂
