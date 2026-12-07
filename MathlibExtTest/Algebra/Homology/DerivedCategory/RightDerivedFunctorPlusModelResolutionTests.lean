/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Homology.SingleHomology
public meta import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusModelNaturality
import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances

/-!
# Native right-resolution clients

The input is the integral singleton complex and its literal degree-zero cycle
with coordinate one. The injective model is subsequently chosen from the
native right-resolution instance. Multiplication by two acts on the input,
the chosen model and the coefficient functor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace RightDerivedFunctorPlusModelResolutionTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ ℤ

local instance moduleDerivedCategory : HasDerivedCategory.{1} C :=
  HasDerivedCategory.standard C

private abbrev K₀ : CochainComplex C ℤ :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A

private abbrev K : CochainComplex.Plus C := ⟨K₀, ⟨0, inferInstance⟩⟩

private abbrev eX : K₀.X 0 ≅ A :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A

private def cycleMap : A ⟶ K₀.cycles 0 :=
  K₀.liftCycles eX.inv 1 ((ComplexShape.up ℤ).next_eq' rfl) (by
    rw [HomologicalComplex.single_obj_d, comp_zero])

private abbrev rawCycle : K₀.cycles 0 := cycleMap (1 : ℤ)
private abbrev rawClass : K₀.homology 0 := K₀.homologyπ 0 rawCycle

private abbrev eH : K₀.homology 0 ≅ A :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A

private lemma classMap_decode : cycleMap ≫ K₀.homologyπ 0 ≫ eH.hom = 𝟙 A := by
  have hcycle : cycleMap ≫ K₀.iCycles 0 = eX.inv := by
    dsimp only [cycleMap]
    exact HomologicalComplex.liftCycles_i _ _ _ _ _
  rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc]
  exact (congrArg (fun m => m ≫ eX.hom) hcycle).trans eX.inv_hom_id

private lemma rawClass_decode : eH.hom rawClass = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom classMap_decode (1 : ℤ)
  simpa only [rawClass, rawCycle, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

private lemma rawClass_ne_zero : rawClass ≠ 0 := by
  intro h
  have h' := rawClass_decode
  rw [h, map_zero] at h'
  norm_num at h'

-- This choice depends only on the native existence theorem, after the raw class.
private def R : (CochainComplex.Plus.localizerMorphism C).RightResolution K :=
  Classical.choice ((inferInstance :
    (CochainComplex.Plus.localizerMorphism C).HasRightResolutions) K)

private abbrev I : CochainComplex.Plus C :=
  (InjectiveObject.ι C).mapCochainComplexPlus.obj R.X₁

private abbrev F : C ⥤ C := 𝟭 C
private abbrev idChart (L : CochainComplex C ℤ) :=
  (Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).app L

private abbrev rawFClass : (F.mapCochainComplexPlus.obj K).obj.homology 0 :=
  HomologicalComplex.homologyMap (idChart K₀).inv 0 rawClass

private abbrev hModel : (F.mapCochainComplexPlus.obj I).obj.homology 0 :=
  HomologicalComplex.homologyMap (F.mapCochainComplexPlus.map R.w).hom 0 rawFClass

private abbrev f₂ : K ⟶ K := (2 : ℕ) • 𝟙 K
private abbrev g₂ : R.X₁ ⟶ R.X₁ := (2 : ℕ) • 𝟙 R.X₁
private abbrev τ₂ : F ⟶ F := (2 : ℕ) • 𝟙 F

private lemma modelSquare :
    R.w ≫ (InjectiveObject.ι C).mapCochainComplexPlus.map g₂ = f₂ ≫ R.w := by
  apply (CochainComplex.Plus.ι C).map_injective
  have hg : g₂.hom = (2 : ℕ) • 𝟙 R.X₁.obj := rfl
  have hf : f₂.hom = (2 : ℕ) • 𝟙 K₀ := rfl
  change R.w.hom ≫ ((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).map
      g₂.hom = f₂.hom ≫ R.w.hom
  have hid : ((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (𝟙 R.X₁.obj) = 𝟙 I.obj :=
    CategoryTheory.Functor.map_id _ _
  rw [hg, hf, CategoryTheory.Functor.map_nsmul, hid]
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    Category.comp_id, Category.id_comp]
  exact Category.comp_id ((2 : ℕ) • R.w.hom)

example : eH.hom rawClass = (1 : ℤ) ∧ rawClass ≠ 0 :=
  ⟨rawClass_decode, rawClass_ne_zero⟩

private lemma rawFClass_decode :
    eH.hom (HomologicalComplex.homologyMap (idChart K₀).hom 0 rawFClass) = (1 : ℤ) := by
  have hid : HomologicalComplex.homologyMap (idChart K₀).inv 0 ≫
      HomologicalComplex.homologyMap (idChart K₀).hom 0 = 𝟙 (K₀.homology 0) := by
    let e : (F.mapCochainComplexPlus.obj K).obj.homology 0 ≅ K₀.homology 0 :=
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).mapIso (idChart K₀)
    exact e.inv_hom_id
  have hraw : HomologicalComplex.homologyMap (idChart K₀).hom 0
      (HomologicalComplex.homologyMap (idChart K₀).inv 0 rawClass) = rawClass := by
    have h := ConcreteCategory.congr_hom hid rawClass
    have hidValue : (ConcreteCategory.hom (𝟙 (K₀.homology 0))) rawClass = rawClass :=
      ConcreteCategory.id_apply rawClass
    simpa only [ConcreteCategory.comp_apply] using h.trans hidValue
  exact (congrArg eH.hom hraw).trans rawClass_decode

private lemma rawFClass_ne_zero : rawFClass ≠ 0 := by
  intro h
  apply rawClass_ne_zero
  exact (ModuleCat.mono_iff_injective
    (HomologicalComplex.homologyMap (idChart K₀).inv 0)).mp inferInstance
      (by simpa only [map_zero] using h)

private lemma hModel_ne_zero : hModel ≠ 0 := by
  have : QuasiIso R.w.hom := R.hw
  have : QuasiIso (F.mapCochainComplexPlus.map R.w).hom :=
    inferInstanceAs (QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map R.w.hom))
  intro h
  apply rawFClass_ne_zero
  exact (ModuleCat.mono_iff_injective
    (HomologicalComplex.homologyMap (F.mapCochainComplexPlus.map R.w).hom 0)).mp inferInstance
      (by simpa only [map_zero] using h)

example : hModel ≠ 0 := hModel_ne_zero

-- The decoder is earned from naturality of the fixed native unit on the chosen resolution.
private instance unitIsIso : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  have : QuasiIso R.w.hom := R.hw
  have : QuasiIso (F.mapCochainComplexPlus.map R.w).hom :=
    inferInstanceAs (QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map R.w.hom))
  have : IsIso (DerivedCategory.Plus.Q.map R.w) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) R.w R.hw
  have : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map R.w)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
      (F.mapCochainComplexPlus.map R.w)
      (show QuasiIso (F.mapCochainComplexPlus.map R.w).hom from inferInstance)
  have : IsIso (F.rightDerivedFunctorPlusUnit.app I) := inferInstance
  have : IsIso (F.rightDerivedFunctorPlusUnit.app
      ((CochainComplex.Plus.localizerMorphism C).functor.obj R.X₁)) := by
    change IsIso (F.rightDerivedFunctorPlusUnit.app I)
    infer_instance
  have h := F.rightDerivedFunctorPlusUnit.naturality R.w
  simp only [Functor.comp_map] at h
  have : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map R.w)) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right (F.rightDerivedFunctorPlusUnit.app K)
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map R.w))

private abbrev unitH := (DerivedCategory.Plus.homologyFunctor C 0).map
  (F.rightDerivedFunctorPlusUnit.app K)

private def reader :
    (DerivedCategory.Plus.homologyFunctor C 0).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) ⟶ A :=
  (asIso unitH).inv ≫
    (DerivedCategory.Plus.homologyFunctorFactorsIso C 0).hom.app
      (F.mapCochainComplexPlus.obj K) ≫
    (HomologicalComplex.homologyMap
      ((idChart K₀).hom) 0) ≫
    eH.hom

example :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map R.w) ≫
        (F.rightDerivedFunctorPlusModelIso R).hom =
      F.rightDerivedFunctorPlusUnit.app K :=
  F.rightDerivedFunctorPlusModelIso_termwise_fac R

example :
    (F.rightDerivedFunctorPlusModelIso R).hom ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map R.w) =
      F.rightDerivedFunctorPlusUnit.app I :=
  F.rightDerivedFunctorPlusModelIso_hom_fac R

example :
    (F.rightDerivedFunctorPlusModelHomologyIso R 0).hom hModel =
      ((DerivedCategory.Plus.homologyFunctorFactorsIso C 0).inv.app
        (F.mapCochainComplexPlus.obj K) ≫
          (DerivedCategory.Plus.homologyFunctor C 0).map
            (F.rightDerivedFunctorPlusUnit.app K)) rawFClass := by
  have h := ConcreteCategory.congr_hom
    (F.rightDerivedFunctorPlusModelHomologyIso_termwise_fac R 0) rawFClass
  simpa only [hModel, ConcreteCategory.comp_apply] using h

example :
    (F.rightDerivedFunctorPlusModelHomologyIso R 0).hom hModel ≠ 0 := by
  intro h
  apply hModel_ne_zero
  exact (ModuleCat.mono_iff_injective
    (F.rightDerivedFunctorPlusModelHomologyIso R 0).hom).mp inferInstance
      (by simpa only [map_zero] using h)

private lemma model_reader_fac :
    HomologicalComplex.homologyMap (F.mapCochainComplexPlus.map R.w).hom 0 ≫
        (F.rightDerivedFunctorPlusModelHomologyIso R 0).hom ≫ reader =
      HomologicalComplex.homologyMap (idChart K₀).hom 0 ≫ eH.hom := by
  let P := F.mapCochainComplexPlus.obj K
  let e : (DerivedCategory.Plus.homologyFunctor C 0).obj (DerivedCategory.Plus.Q.obj P) ≅
      P.obj.homology 0 := (DerivedCategory.Plus.homologyFunctorFactorsIso C 0).app P
  let u : (DerivedCategory.Plus.homologyFunctor C 0).obj (DerivedCategory.Plus.Q.obj P) ≅
      (DerivedCategory.Plus.homologyFunctor C 0).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) := asIso unitH
  let r : P.obj.homology 0 ⟶ A :=
    HomologicalComplex.homologyMap (idChart K₀).hom 0 ≫ eH.hom
  have hfac := F.rightDerivedFunctorPlusModelHomologyIso_termwise_fac R 0
  change HomologicalComplex.homologyMap (F.mapCochainComplexPlus.map R.w).hom 0 ≫
      (F.rightDerivedFunctorPlusModelHomologyIso R 0).hom = e.inv ≫ u.hom at hfac
  have hr : reader = u.inv ≫ e.hom ≫ r := rfl
  rw [hr, ← Category.assoc, hfac]
  change (e.inv ≫ u.hom) ≫ (u.inv ≫ e.hom ≫ r) = r
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

private lemma model_reader_value :
    reader ((F.rightDerivedFunctorPlusModelHomologyIso R 0).hom hModel) = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom model_reader_fac rawFClass
  simp only [ConcreteCategory.comp_apply] at h
  rw [h]
  exact rawFClass_decode

example :
    reader ((F.rightDerivedFunctorPlusModelHomologyIso R 0).hom hModel) = (1 : ℤ) :=
  model_reader_value

example :
    reader ((F.rightDerivedFunctorPlusModelHomologyIso R 0).hom
      (2 • hModel)) = (2 : ℤ) := by
  rw [map_nsmul, map_nsmul, model_reader_value]
  norm_num

example :
    eH.hom (HomologicalComplex.homologyMap f₂.hom 0 rawClass) = (2 : ℤ) := by
  have hf : f₂.hom = (2 : ℕ) • 𝟙 K₀ := rfl
  change eH.hom
    (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).map f₂.hom)
      rawClass) = (2 : ℤ)
  have hid : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).map
      (𝟙 K₀) = 𝟙 (K₀.homology 0) := CategoryTheory.Functor.map_id _ _
  rw [hf, CategoryTheory.Functor.map_nsmul, hid]
  change eH.hom ((2 : ℕ) • rawClass) = (2 : ℤ)
  rw [map_nsmul, rawClass_decode]
  norm_num

private abbrev modelMap₂ : F.mapCochainComplexPlus.obj I ⟶ F.mapCochainComplexPlus.obj I :=
  F.mapCochainComplexPlus.map ((InjectiveObject.ι C).mapCochainComplexPlus.map g₂)

example :
    reader ((F.rightDerivedFunctorPlusModelHomologyIso R 0).hom
      (HomologicalComplex.homologyMap modelMap₂.hom 0 hModel)) = (2 : ℤ) := by
  have hm : modelMap₂ = (2 : ℕ) • 𝟙 (F.mapCochainComplexPlus.obj I) := by
    apply (CochainComplex.Plus.ι C).map_injective
    have hg : g₂.hom = (2 : ℕ) • 𝟙 R.X₁.obj := rfl
    change (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).map g₂.hom) =
        (2 : ℕ) • 𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj R.X₁.obj))
    rw [hg, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have hmh : modelMap₂.hom =
      (2 : ℕ) • 𝟙 ((F.mapCochainComplexPlus.obj I).obj) := congrArg (fun f => f.hom) hm
  change reader ((F.rightDerivedFunctorPlusModelHomologyIso R 0).hom
    (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).map
      modelMap₂.hom) hModel)) = (2 : ℤ)
  have hid : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).map
      (𝟙 ((F.mapCochainComplexPlus.obj I).obj)) =
      𝟙 ((F.mapCochainComplexPlus.obj I).obj.homology 0) :=
    CategoryTheory.Functor.map_id _ _
  rw [hmh, CategoryTheory.Functor.map_nsmul, hid]
  change reader ((F.rightDerivedFunctorPlusModelHomologyIso R 0).hom
    ((2 : ℕ) • hModel)) = (2 : ℤ)
  rw [map_nsmul, map_nsmul, model_reader_value]
  norm_num

example :
    DerivedCategory.Plus.Q.map
        (F.mapCochainComplexPlus.map
          ((InjectiveObject.ι C).mapCochainComplexPlus.map g₂)) ≫
        (F.rightDerivedFunctorPlusModelIso R).hom =
      (F.rightDerivedFunctorPlusModelIso R).hom ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f₂) :=
  F.rightDerivedFunctorPlusModelIso_naturality R R f₂ g₂ modelSquare

example :
    (F.rightDerivedFunctorPlusModelIso R).hom ≫
        τ₂.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (τ₂.mapCochainComplexPlus.app I) ≫
        (F.rightDerivedFunctorPlusModelIso R).hom :=
  τ₂.rightDerivedFunctorPlusModelIso_naturality R

example :
    eH.hom (HomologicalComplex.homologyMap (idChart K₀).hom 0
      (HomologicalComplex.homologyMap (τ₂.mapCochainComplexPlus.app K).hom 0 rawFClass)) =
        (2 : ℤ) := by
  have ht : τ₂.mapCochainComplexPlus.app K =
      (2 : ℕ) • 𝟙 (F.mapCochainComplexPlus.obj K) := by
    simp only [τ₂, two_nsmul, NatTrans.mapCochainComplexPlus_add,
      NatTrans.mapCochainComplexPlus_id, CategoryTheory.NatTrans.app_add,
      NatTrans.id_app]
  have hth : (τ₂.mapCochainComplexPlus.app K).hom =
      (2 : ℕ) • 𝟙 ((F.mapCochainComplexPlus.obj K).obj) :=
    congrArg (fun f => f.hom) ht
  change eH.hom (HomologicalComplex.homologyMap (idChart K₀).hom 0
    (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).map
      (τ₂.mapCochainComplexPlus.app K).hom) rawFClass)) = (2 : ℤ)
  have hid : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).map
      (𝟙 ((F.mapCochainComplexPlus.obj K).obj)) =
      𝟙 ((F.mapCochainComplexPlus.obj K).obj.homology 0) :=
    CategoryTheory.Functor.map_id _ _
  rw [hth, CategoryTheory.Functor.map_nsmul, hid]
  change eH.hom (HomologicalComplex.homologyMap (idChart K₀).hom 0
    ((2 : ℕ) • rawFClass)) = (2 : ℤ)
  rw [map_nsmul, map_nsmul, rawFClass_decode]
  norm_num

example :
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)).IsGE 0 :=
  F.rightDerivedFunctorPlus_obj_isGE ((DerivedCategory.Plus.singleFunctor C 0).obj A) 0

-- The singleton unit and comparison recover the integral coefficient one.
example :
    F.rightDerivedZeroIsoSelf.hom.app A
      ((F.rightDerivedFunctorPlusSingleIso 0).hom.app A
        ((F.rightDerivedFunctorPlusSingleUnit 0).app A (1 : ℤ))) = (1 : ℤ) := by
  have h : F.rightDerivedFunctorPlusSingleUnit 0 ≫
      (F.rightDerivedFunctorPlusSingleIso 0).hom ≫ F.rightDerivedZeroIsoSelf.hom = 𝟙 F := by
    rw [← Category.assoc, F.rightDerivedFunctorPlusSingleIso_zero_unit,
      ← F.rightDerivedZeroIsoSelf_inv]
    exact F.rightDerivedZeroIsoSelf.inv_hom_id
  have hvalue := ConcreteCategory.congr_hom (congrArg (fun η => η.app A) h) (1 : ℤ)
  simpa only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] using hvalue

example :
    F.rightDerivedFunctorPlusSingleIso 0 = F.rightDerivedFunctorPlusSingleZeroIso :=
  F.rightDerivedFunctorPlusSingleIso_zero_eq

end RightDerivedFunctorPlusModelResolutionTests

universe u w

open AlgebraicGeometry

-- These use the four canonical global instances and the native Γ adjunction.
example (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology (AddCommGrpCat.{max u w}) := inferInstance

example (X : Scheme.{u}) :
    IsGrothendieckAbelian.{max u w} (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w})) :=
  inferInstance

example (X : Scheme.{u}) :
    HasExt.{max u w} (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w})) := inferInstance

example (X : Scheme.{u}) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).Additive := inferInstance

example (X : Scheme.{u}) :
    PreservesFiniteLimits (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})) :=
  inferInstance

section IndependentUniverses

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

example : F.rightDerivedFunctorPlus.LeftTExact
    DerivedCategory.Plus.TStructure.t DerivedCategory.Plus.TStructure.t := inferInstance

end IndependentUniverses
