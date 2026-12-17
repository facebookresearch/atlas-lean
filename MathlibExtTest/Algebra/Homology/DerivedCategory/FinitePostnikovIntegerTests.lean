/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikov
public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikovModelUnit
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.NatInt

/-!
# Integral readouts of a finite Postnikov interval

The input has zero differential and a copy of `ℤ/4` in every degree at most
one. It is unbounded below. Restriction along `ℤ → ℤ/4` is exact. A direct
inclusion and projection of the degree-zero summand give the detector for its
derived interval class. The E₂ class is formed through the native cycle map
and quotient projection before defining its reader. Multiplication by two
sends its readout from one to two to zero; multiplication by three gives three.
-/

@[expose] public section

namespace MathlibExtTest.FinitePostnikovInteger

open CategoryTheory Category Limits HomologicalComplex ComposableArrows
open DerivedCategory.FinitePostnikov

abbrev R := ZMod 4
abbrev C := ModuleCat.{0} R
abbrev D := ModuleCat.{0} ℤ

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

abbrev M : C := ModuleCat.of R R
abbrev F : C ⥤ D := ModuleCat.restrictScalars.{0} (Int.castRingHom R)

/-- The unbounded-below zero-differential half-line. -/
noncomputable def input : CochainComplex C ℤ where
  X n := if n ≤ 1 then M else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d _ _ _ := by simp

lemma input_term_nonzero (n : ℤ) (hn : n ≤ 1) : ¬ IsZero (input.X n) := by
  intro h
  change IsZero (if n ≤ 1 then M else 0) at h
  rw [if_pos hn] at h
  have e : (1 : R) = 0 := by
    simpa using ConcreteCategory.congr_hom (h.eq_of_src (𝟙 M) 0) (1 : R)
  exact (by decide : (1 : R) ≠ 0) e

example : ¬ ∃ a : ℤ, input.IsGE a := by
  rintro ⟨a, ha⟩
  letI := ha
  let n := min (a - 1) 0
  have hn : n < a := by dsimp [n]; omega
  have h : IsZero (input.homology n) := (input.exactAt_of_isGE a n hn).isZero_homology
  let e : input.homology n ≅ input.X n :=
    (input.isoHomologyπ (n - 1) n (by simp) rfl).symm ≪≫
      input.iCyclesIso n (n + 1) (by simp) rfl
  exact input_term_nonzero n (by dsimp [n]; omega) (h.of_iso e.symm)

noncomputable abbrev single : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) 0).obj M

/-- Direct source inclusion, independent of the derived interval reader. -/
noncomputable def include : single ⟶ input :=
  mkHomFromSingle (𝟙 M) (fun _ _ ↦ by simp [input])

/-- Direct degree-zero projection, independent of the inclusion's image. -/
noncomputable def project : input ⟶ single :=
  mkHomToSingle (𝟙 M) (fun _ _ ↦ by simp [input])

lemma include_project : include ≫ project = 𝟙 single := by
  ext n
  by_cases hn : n = 0
  · subst n; simp [include, project]
  · exact (isZero_single_obj_X (.up ℤ) 0 M n hn).eq_of_src _ _

lemma source_four : (4 : ℕ) • 𝟙 input = 0 := by
  ext n x
  change (4 : ℕ) • x = 0
  rw [← Nat.cast_smul_eq_nsmul R]
  simp only [(show (4 : R) = 0 from by decide), zero_smul]

noncomputable abbrev U : CochainComplex.Plus C := ⟨single, ⟨0, inferInstance⟩⟩
noncomputable abbrev J : CochainComplex D ℤ := (F.mapCochainComplexPlus.obj U).obj
noncomputable abbrev A : DerivedCategory C := DerivedCategory.Q.obj input
noncomputable abbrev I := (cohomologyFunctor F).obj A
abbrev f : (0 : ℤ) ⟶ 1 := homOfLE (by decide)
noncomputable abbrev H := DerivedCategory.Plus.homologyFunctor D 0

local instance : F.PreservesHomology :=
  ((Functor.exact_tfae F).out 4 3).mp ⟨inferInstance, inferInstance⟩

local instance : IsIso F.rightDerivedFunctorPlusUnit := by
  apply Functor.isIso_of_isRightDerivedFunctor_of_inverts F.rightDerivedFunctorPlus
  intro K L φ hφ
  letI : QuasiIso φ.hom := hφ
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D)
    (F.mapCochainComplexPlus.map φ) (by
      change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map φ.hom)
      infer_instance)

noncomputable def unitIso : DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj U) ≅
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj U) :=
  asIso (F.rightDerivedFunctorPlusUnit.app U)

/-- The literal coefficient cycle, before the homology reader. -/
noncomputable def baseCycle : J.X 0 ⟶ J.cycles 0 :=
  J.liftCycles (𝟙 _) 1 (by simp) (by simp [J])

noncomputable def baseClass : J.homology 0 :=
  (J.homologyπ 0).hom (baseCycle.hom (1 : R))

noncomputable def homologyXIso : J.homology 0 ≅ F.obj M :=
  (J.isoHomologyπ (-1) 0 (by simp) (by simp [J])).symm ≪≫
    J.iCyclesIso 0 1 (by simp) (by simp [J])

lemma baseClass_read : homologyXIso.hom.hom baseClass = (1 : R) := by
  have h : baseCycle ≫ J.homologyπ 0 ≫ homologyXIso.hom = 𝟙 _ := by
    let e := J.isoHomologyπ (-1) 0 (by simp) (by simp [J])
    let z := J.iCyclesIso 0 1 (by simp) (by simp [J])
    change baseCycle ≫ e.hom ≫ e.inv ≫ z.hom = 𝟙 _
    rw [Iso.hom_inv_id_assoc]
    change baseCycle ≫ J.iCycles 0 = 𝟙 _
    exact J.liftCycles_i (𝟙 _) 1 (by simp) (by simp [J])
  simpa [baseClass, ModuleCat.comp_apply] using ConcreteCategory.congr_hom h (1 : R)

noncomputable abbrev eH := (DerivedCategory.homologyFunctorFactors D 0).app J
noncomputable def baseDerivedClass : H.obj
    (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj U)) :=
  eH.inv.hom baseClass

noncomputable def baseReader : H.obj
    (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj U)) ⟶ F.obj M :=
  eH.hom ≫ homologyXIso.hom

lemma baseDerivedClass_read : baseReader.hom baseDerivedClass = (1 : R) := by
  change ((eH.inv ≫ eH.hom ≫ homologyXIso.hom).hom baseClass) = 1
  rw [Iso.inv_hom_id_assoc]
  exact baseClass_read

/-- The singleton interval Iso is earned from its native truncation units. -/
noncomputable def singleIntervalIso : DerivedCategory.Plus.Q.obj U ≅
    (intervalFunctor 0 1).obj (DerivedCategory.Q.obj single) := by
  let X := DerivedCategory.Q.obj single
  letI : IsIso ((DerivedCategory.TStructure.t.truncLTι 1).app X) :=
    (DerivedCategory.TStructure.t.isLE_iff_isIso_truncLTι_app 0 1 (by decide) X).mp
      (by dsimp [X]; infer_instance)
  exact ObjectProperty.isoMk (asIso
    (inv ((DerivedCategory.TStructure.t.truncLTι 1).app X) ≫
      (DerivedCategory.TStructure.t.truncGEπ 0).app
        ((DerivedCategory.TStructure.t.truncLT 1).obj X)))

noncomputable def t : DerivedCategory.Plus.Q.obj U ⟶ (intervalFunctor 0 1).obj A :=
  singleIntervalIso.hom ≫ (intervalFunctor 0 1).map (DerivedCategory.Q.map include)
noncomputable def v : (intervalFunctor 0 1).obj A ⟶ DerivedCategory.Plus.Q.obj U :=
  (intervalFunctor 0 1).map (DerivedCategory.Q.map project) ≫ singleIntervalIso.inv

lemma t_v : t ≫ v = 𝟙 _ := by
  simp only [t, v, Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
    include_project, Functor.map_id, Category.id_comp, Category.comp_id, Iso.hom_inv_id]

/-- The interval input class is obtained from the original coefficient cycle. -/
noncomputable def intervalClass : (I.H 0).obj (mk₁ f) := by
  change H.obj (F.rightDerivedFunctorPlus.obj ((intervalFunctor 0 1).obj A))
  exact (H.map (F.rightDerivedFunctorPlus.map t)).hom
    ((H.mapIso unitIso).hom.hom baseDerivedClass)

noncomputable def intervalReader : (I.H 0).obj (mk₁ f) ⟶ F.obj M :=
  H.map (F.rightDerivedFunctorPlus.map v) ≫ (H.mapIso unitIso).inv ≫ baseReader

lemma intervalClass_read : intervalReader.hom intervalClass = (1 : R) := by
  have h : (H.mapIso unitIso).hom ≫ H.map (F.rightDerivedFunctorPlus.map t) ≫
      H.map (F.rightDerivedFunctorPlus.map v) ≫ (H.mapIso unitIso).inv = 𝟙 _ := by
    simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
      t_v, Functor.map_id, Category.id_comp, Category.comp_id, Iso.hom_inv_id]
  calc
    _ = baseReader.hom baseDerivedClass := by
      simpa [intervalReader, intervalClass, Category.assoc, ModuleCat.comp_apply] using
        ConcreteCategory.congr_hom (congrArg (fun k ↦ k ≫ baseReader) h) baseDerivedClass
    _ = 1 := baseDerivedClass_read

/-- The E₂ projection uses the native cycle map and the actual quotient π. -/
noncomputable def pageProjection : (I.H 0).obj (mk₁ f) ⟶ ((spectralSequence F A).page 2).X (0, 0) :=
  I.toCycles (𝟙 0) f f (by simp) 0 ≫ I.πE (𝟙 0) f (𝟙 1) (-1) 0 1 ≫
    (I.spectralSequencePageXIso CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt
      2 (by decide) (0, 0) 0 0 1 1 rfl rfl rfl rfl (-1) 0 1 rfl).inv

lemma pageProjection_read : pageProjection ≫ (pageTwoIso F A (0, 0)).hom = 𝟙 _ := by
  unfold pageProjection
  rw [← I.cyclesIsoH_inv f 0 1 rfl, ← I.cyclesIsoH_hom_EIsoH_inv (-1) 0 1 rfl rfl f]
  simp [pageProjection, pageTwoIso, cohomologyIntervalIso, intervalIso, Category.assoc,
    I.spectralSequenceFirstPageXIso_hom
      CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt (0, 0) 0 1 rfl rfl (-1) 0 1 rfl]

noncomputable def pageClass := pageProjection.hom intervalClass
noncomputable def pageReader := (pageTwoIso F A (0, 0)).hom ≫ intervalReader

lemma pageClass_read : pageReader.hom pageClass = (1 : R) := by
  calc
    _ = intervalReader.hom intervalClass := by
      simpa [pageReader, pageClass, ModuleCat.comp_apply] using
        ConcreteCategory.congr_hom (congrArg (fun k ↦ k ≫ intervalReader) pageProjection_read)
          intervalClass
    _ = 1 := intervalClass_read

/-- This is induced by the actual coefficient cochain map `n • id(input)`. -/
noncomputable def coefficientMap (n : ℕ) : (I.H 0).obj (mk₁ f) ⟶ (I.H 0).obj (mk₁ f) :=
  H.map (F.rightDerivedFunctorPlus.map
    ((intervalFunctor 0 1).map (DerivedCategory.Q.map (n • 𝟙 input))))

lemma coefficientMap_eq (n : ℕ) : coefficientMap n = n • 𝟙 _ := by
  have h : (intervalFunctor 0 1).map (DerivedCategory.Q.map (n • 𝟙 input)) = n • 𝟙 _ := by
    apply DerivedCategory.Plus.ι.map_injective
    simp [intervalFunctor]
  simp [coefficientMap, h]

noncomputable def pageCoefficientMap (n : ℕ) :=
  (pageTwoIso F A (0, 0)).hom ≫ coefficientMap n ≫ (pageTwoIso F A (0, 0)).inv

lemma pageCoefficientMap_eq (n : ℕ) : pageCoefficientMap n = n • 𝟙 _ := by
  simp [pageCoefficientMap, coefficientMap_eq, Category.assoc]

lemma pageTwoSquared : pageCoefficientMap 2 ≫ pageCoefficientMap 2 = 0 := by
  have h : (4 : ℕ) • 𝟙 (((spectralSequence F A).page 2).X (0, 0)) = 0 := by
    have h0 : (intervalFunctor 0 1).map
        (DerivedCategory.Q.map ((4 : ℕ) • 𝟙 input)) = 0 := by
      apply DerivedCategory.Plus.ι.map_injective
      simp [intervalFunctor, source_four]
    rw [← pageCoefficientMap_eq 4]
    simp [pageCoefficientMap, coefficientMap, h0]
  simpa [pageCoefficientMap_eq, nsmul_comp, comp_nsmul, smul_smul] using h

example : pageClass ≠ 0 := by
  intro h
  have e := pageClass_read
  rw [h, map_zero] at e
  exact (by decide : (0 : R) ≠ 1) e

lemma pageTwice_read : pageReader.hom ((pageCoefficientMap 2).hom pageClass) = (2 : R) := by
  rw [pageCoefficientMap_eq]
  change pageReader.hom (2 • pageClass) = 2
  rw [map_nsmul, pageClass_read]
  decide

example : (pageCoefficientMap 2).hom pageClass ≠ 0 := by
  intro h
  have e := pageTwice_read
  rw [h, map_zero] at e
  exact (by decide : (0 : R) ≠ 2) e

example : (pageCoefficientMap 2).hom ((pageCoefficientMap 2).hom pageClass) = 0 := by
  simpa using ConcreteCategory.congr_hom pageTwoSquared pageClass

example : pageReader.hom ((pageCoefficientMap 2).hom
    ((pageCoefficientMap 2).hom pageClass)) = (0 : R) := by
  rw [pageCoefficientMap_eq]
  change pageReader.hom (2 • (2 • pageClass)) = 0
  rw [map_nsmul, map_nsmul, pageClass_read]
  decide

example : pageReader.hom ((pageCoefficientMap 3).hom pageClass) = (3 : R) := by
  rw [pageCoefficientMap_eq]
  change pageReader.hom (3 • pageClass) = 3
  rw [map_nsmul, pageClass_read]
  decide

example : IsZero ((DerivedCategory.Plus.homologyFunctor C (-1)).obj
    ((intervalFunctor 0 2).obj A)) :=
  DerivedCategory.Plus.isZero_homology_of_isGE _ 0 (-1) (by decide)

example : IsZero ((DerivedCategory.Plus.homologyFunctor C 2).obj
    ((intervalFunctor 0 2).obj A)) :=
  DerivedCategory.Plus.isZero_homology_of_isLE _ 1 2 (by decide)

example : IsIso ((modelDerivedUnit F 0 2).app input) := by
  dsimp [modelDerivedUnit]
  infer_instance

example : (H.map (F.rightDerivedFunctorPlus.map
    (triangle A 0 1 2 (by decide) (by decide)).mor₂)).hom
      ((H.map (F.rightDerivedFunctorPlus.map
        (triangle A 0 1 2 (by decide) (by decide)).mor₁)).hom intervalClass) = 0 := by
  have h : H.map (F.rightDerivedFunctorPlus.map
      (triangle A 0 1 2 (by decide) (by decide)).mor₁) ≫
        H.map (F.rightDerivedFunctorPlus.map
          (triangle A 0 1 2 (by decide) (by decide)).mor₂) = 0 := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      Pretriangulated.comp_distTriang_mor_zero₁₂ _ (triangle_distinguished A 0 1 2
        (by decide) (by decide)), Functor.map_zero, Functor.map_zero]
  simpa using ConcreteCategory.congr_hom h intervalClass

end MathlibExtTest.FinitePostnikovInteger
