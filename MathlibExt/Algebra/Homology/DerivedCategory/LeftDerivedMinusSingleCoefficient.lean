/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusSingleFunctor

/-!
# Coefficient maps and singleton counits

The bounded-above coefficient map commutes with the actual cochain singleton
counit and the canonical ordinary reader. Its identity and composition laws
follow from the constructed comparison with ordinary left derivation.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) {X : C}

/-- The singleton homology chart preserves the actual coefficient transformation. -/
@[reassoc]
theorem mappedSingleHomologyZeroIso_naturality :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app
        ((CochainComplex.singleFunctor C 0).obj X)) 0 ≫
        (mappedSingleHomologyZeroIso (X := X) G).hom =
      (mappedSingleHomologyZeroIso (X := X) F).hom ≫ α.app X := by
  let S := (CochainComplex.singleFunctor C 0).obj X
  let K := (F.mapHomologicalComplex (.up ℤ)).obj S
  let L := (G.mapHomologicalComplex (.up ℤ)).obj S
  let δ := (α.mapHomologicalComplex (.up ℤ)).app S
  let qF := K.pOpcyclesIso (-1) 0 rfl (mappedSingle_d (X := X) F (-1) 0)
  let qG := L.pOpcyclesIso (-1) 0 rfl (mappedSingle_d (X := X) G (-1) 0)
  have h : opcyclesMap δ 0 ≫ qG.inv = qF.inv ≫ α.app (S.X 0) := by
    apply (cancel_epi (K.pOpcycles 0)).1
    have h' : (K.pOpcycles 0 ≫ opcyclesMap δ 0) ≫ qG.inv =
        (K.pOpcycles 0 ≫ qF.inv) ≫ α.app (S.X 0) := by
      rw [HomologicalComplex.p_opcyclesMap]
      change (α.app (S.X 0) ≫ qG.hom) ≫ qG.inv =
        (qF.hom ≫ qF.inv) ≫ α.app (S.X 0)
      simp only [Category.assoc, qG.hom_inv_id, qF.hom_inv_id_assoc,
        Category.comp_id]
    simpa only [Category.assoc] using h'
  have h' : opcyclesMap δ 0 ≫ qG.inv ≫
      G.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom =
        qF.inv ≫ α.app (S.X 0) ≫
          G.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom := by
    simpa only [Category.assoc] using congrArg
      (fun a => a ≫ G.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom) h
  change homologyMap δ 0 ≫
      (L.homologyι 0 ≫ qG.inv ≫ G.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom) =
    (K.homologyι 0 ≫ qF.inv ≫ F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom) ≫
      α.app X
  simp only [Category.assoc]
  rw [HomologicalComplex.homologyι_naturality_assoc, h',
    ← α.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom]

variable [EnoughProjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- The actual localized cochain singleton counit is natural in the coefficient map. -/
@[reassoc]
theorem minusSingleCohomologyCounit_coefficient_naturality :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D 0).map
        (α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) ≫
        minusSingleCohomologyCounit (X := X) G 0 =
      minusSingleCohomologyCounit (X := X) F 0 ≫
        homologyMap ((α.mapHomologicalComplex (.up ℤ)).app
          ((CochainComplex.singleFunctor C 0).obj X)) 0 := by
  let H := DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D 0
  let S := singleMinusInput X
  let a := α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj S)
  let b := (DerivedCategory.Minus.Q D).map (α.mapCochainComplexMinus.app S)
  let εF := F.leftDerivedFunctorMinusCounit.app S
  let εG := G.leftDerivedFunctorMinusCounit.app S
  let δ := (α.mapHomologicalComplex (.up ℤ)).app S.obj
  let eF := (DerivedCategory.homologyFunctorFactors D 0).hom.app
    ((F.mapHomologicalComplex (.up ℤ)).obj S.obj)
  let eG := (DerivedCategory.homologyFunctorFactors D 0).hom.app
    ((G.mapHomologicalComplex (.up ℤ)).obj S.obj)
  have hε : a ≫ εG = εF ≫ b :=
    Functor.leftDerivedNatTrans_app F.leftDerivedFunctorMinus G.leftDerivedFunctorMinus
      F.leftDerivedFunctorMinusCounit G.leftDerivedFunctorMinusCounit
      (CochainComplex.Minus.quasiIso C) (DerivedCategory.LeftDerivedMinus.underivedMap α) S
  have h : H.map b ≫ eG = eF ≫ homologyMap δ 0 :=
    (DerivedCategory.homologyFunctorFactors D 0).hom.naturality δ
  change H.map a ≫ (H.map εG ≫ eG) = (H.map εF ≫ eF) ≫ homologyMap δ 0
  rw [← Category.assoc, ← H.map_comp, hε, H.map_comp, Category.assoc, h, ← Category.assoc]

end CategoryTheory.ProjectiveResolution

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughProjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- The singleton coefficient map of the identity transformation is the identity. -/
@[simp]
theorem leftDerivedFunctorMinusSingleHomology_id (F : C ⥤ D) [F.Additive] (p : ℕ) :
    (𝟙 F).leftDerivedFunctorMinusSingleHomology p = 𝟙 _ := by
  apply (cancel_mono (F.leftDerivedFunctorMinusSingleIso p).hom).1
  rw [(𝟙 F).leftDerivedFunctorMinusSingleIso_naturality p, NatTrans.leftDerived_id,
    Category.comp_id, Category.id_comp]

/-- The singleton coefficient map preserves composition of transformations. -/
@[reassoc]
theorem leftDerivedFunctorMinusSingleHomology_comp (α : F ⟶ G) (β : G ⟶ H) (p : ℕ) :
    (α ≫ β).leftDerivedFunctorMinusSingleHomology p =
      α.leftDerivedFunctorMinusSingleHomology p ≫ β.leftDerivedFunctorMinusSingleHomology p := by
  apply (cancel_mono (H.leftDerivedFunctorMinusSingleIso p).hom).1
  calc
    _ = (F.leftDerivedFunctorMinusSingleIso p).hom ≫ NatTrans.leftDerived (α ≫ β) p :=
      (α ≫ β).leftDerivedFunctorMinusSingleIso_naturality p
    _ = (F.leftDerivedFunctorMinusSingleIso p).hom ≫
        (NatTrans.leftDerived α p ≫ NatTrans.leftDerived β p) := by rw [NatTrans.leftDerived_comp]
    _ = ((F.leftDerivedFunctorMinusSingleIso p).hom ≫ NatTrans.leftDerived α p) ≫
        NatTrans.leftDerived β p := (Category.assoc _ _ _).symm
    _ = (α.leftDerivedFunctorMinusSingleHomology p ≫
        (G.leftDerivedFunctorMinusSingleIso p).hom) ≫ NatTrans.leftDerived β p := by
      rw [← α.leftDerivedFunctorMinusSingleIso_naturality p]
    _ = α.leftDerivedFunctorMinusSingleHomology p ≫
        ((G.leftDerivedFunctorMinusSingleIso p).hom ≫ NatTrans.leftDerived β p) :=
      Category.assoc _ _ _
    _ = α.leftDerivedFunctorMinusSingleHomology p ≫
        (β.leftDerivedFunctorMinusSingleHomology p ≫ (H.leftDerivedFunctorMinusSingleIso p).hom) := by
      rw [← β.leftDerivedFunctorMinusSingleIso_naturality p]
    _ = _ := (Category.assoc _ _ _).symm

/-- Coefficient application preserves the actual singleton counit. -/
@[reassoc]
theorem leftDerivedFunctorMinusSingleCounit_naturality (α : F ⟶ G) :
    α.leftDerivedFunctorMinusSingleHomology 0 ≫ G.leftDerivedFunctorMinusSingleCounit =
      F.leftDerivedFunctorMinusSingleCounit ≫ α := by
  apply NatTrans.ext
  funext X
  change (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D 0).map
    (α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj
      (ProjectiveResolution.singleMinusInput X))) ≫ G.leftDerivedFunctorMinusSingleCounit.app X =
      F.leftDerivedFunctorMinusSingleCounit.app X ≫ α.app X
  rw [G.leftDerivedFunctorMinusSingleCounit_cochain X,
    F.leftDerivedFunctorMinusSingleCounit_cochain X, ← Category.assoc,
    ProjectiveResolution.minusSingleCohomologyCounit_coefficient_naturality α,
    Category.assoc, ProjectiveResolution.mappedSingleHomologyZeroIso_naturality α]
  simp only [Category.assoc]

/-- For right-exact functors the singleton self comparisons preserve coefficient maps. -/
@[reassoc]
theorem leftDerivedFunctorMinusSingleZeroIsoSelf_naturality
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] (α : F ⟶ G) :
    α.leftDerivedFunctorMinusSingleHomology 0 ≫ G.leftDerivedFunctorMinusSingleZeroIsoSelf.hom =
      F.leftDerivedFunctorMinusSingleZeroIsoSelf.hom ≫ α := by
  change α.leftDerivedFunctorMinusSingleHomology 0 ≫ G.leftDerivedFunctorMinusSingleCounit =
    F.leftDerivedFunctorMinusSingleCounit ≫ α
  exact α.leftDerivedFunctorMinusSingleCounit_naturality

end CategoryTheory.NatTrans
