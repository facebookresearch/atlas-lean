/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedPlusSingle
public import MathlibExt.Algebra.Homology.KInjective.HomotopyModelMaps
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Actual rational projection on two native right-derived models

The rational two-coordinate module is injective by native Baer's
criterion. Its first-coordinate projector is nonzero and nonmonic.
Native R-plus and the ordinary zero-derived comparison give actual
cohomology classes with readouts `(1,0)` and `(0,1)`. The actual
derived projector retains the first class and kills the second.
The native single complex and native extended self-resolution are
two actual K-injective models; the canonical model map is read
before comparing its original projection component.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace RightDerivedRationalProjectionModels

abbrev C := ModuleCat ℚ
abbrev D := AddCommGrpCat
abbrev V := ModuleCat.of ℚ (ℚ × ℚ)
abbrev F : C ⥤ D := forget₂ C D

local instance : HasDerivedCategory C := HasDerivedCategory.standard C
local instance : HasDerivedCategory D := HasDerivedCategory.standard D

private theorem injectiveV : Injective V := by
  have h : Module.Baer ℚ (ℚ × ℚ) := by
    intro I g
    rcases Ideal.eq_bot_or_top I with hI | hI
    · subst I
      refine ⟨0, ?_⟩
      intro x hx
      have hx0 : x = 0 := by simpa using hx
      subst x
      simp
    · subst I
      let g' : ℚ →ₗ[ℚ] (ℚ × ℚ) :=
        { toFun := fun x => g ⟨x, by simp⟩
          map_add' := fun x y => by simpa using g.map_add ⟨x, by simp⟩ ⟨y, by simp⟩
          map_smul' := fun r x => by simpa using g.map_smul r ⟨x, by simp⟩ }
      exact ⟨g', fun _ _ => rfl⟩
  letI : Module.Injective ℚ (ℚ × ℚ) := Module.Baer.injective h
  exact Module.injective_object_of_injective_module ℚ (ℚ × ℚ)

local instance : Injective V := injectiveV

def projection : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x.1, 0)
    map_add' := fun _ _ => by ext <;> simp
    map_smul' := fun _ _ => by ext <;> simp }

theorem projection_first : projection.hom (1, 0) = (1, 0) := rfl
theorem projection_second : projection.hom (0, 1) = 0 := rfl

theorem projection_idempotent : projection ≫ projection = projection := by
  apply ModuleCat.hom_ext
  ext x
  rfl

theorem projection_nonzero : projection ≠ 0 := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => (f.hom (1, 0)).1) h
  norm_num [projection] at hx

theorem projection_not_mono : ¬ Mono projection := by
  intro h
  have hi := (ModuleCat.mono_iff_injective projection).mp h
  have hx : (0, 1 : ℚ) = (0, 0 : ℚ) := hi (by rfl)
  have := congrArg Prod.snd hx
  norm_num at this

abbrev A := CochainComplex.Plus.singleZero V
abbrev I := InjectiveResolution.self V

def comparison :
    (DerivedCategory.Plus.homologyFunctor D 0).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)) ≅ F.obj V :=
  F.rightDerivedFunctorPlusSingleModelIso V I 0 ≪≫ (F.rightDerivedZeroIsoSelf).app V

abbrev Value := (DerivedCategory.Plus.homologyFunctor D 0).obj
  (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A))

def firstClass : Value := comparison.inv (1, 0)
def secondClass : Value := comparison.inv (0, 1)

theorem firstClass_readout : comparison.hom firstClass = (1, 0) := by
  exact comparison.inv_hom_id_apply _

theorem secondClass_readout : comparison.hom secondClass = (0, 1) := by
  exact comparison.inv_hom_id_apply _

theorem firstClass_nonzero : firstClass ≠ 0 := by
  intro h
  have hx := congrArg (fun x => (comparison.hom x).1) h
  simp only [firstClass_readout, map_zero] at hx
  norm_num at hx

theorem secondClass_nonzero : secondClass ≠ 0 := by
  intro h
  have hx := congrArg (fun x => (comparison.hom x).2) h
  simp only [secondClass_readout, map_zero] at hx
  norm_num at hx

def derivedProjection : Value ⟶ Value :=
  (DerivedCategory.Plus.homologyFunctor D 0).map
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      ((CochainComplex.Plus.singleZeroFunctor (C := C)).map projection)))

theorem derivedProjection_comparison :
    derivedProjection ≫ comparison.hom = comparison.hom ≫ F.map projection := by
  have hI : I.ι ≫ (CochainComplex.single₀ C).map projection =
      (CochainComplex.single₀ C).map projection ≫ I.ι := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  have h := F.rightDerivedFunctorPlusSingleModelIso_naturality projection I I
    ((CochainComplex.single₀ C).map projection) hI 0
  have hz := (F.rightDerivedZeroIsoSelf).hom.naturality projection
  change derivedProjection ≫
      ((F.rightDerivedFunctorPlusSingleModelIso V I 0).hom ≫
        (F.rightDerivedZeroIsoSelf).hom.app V) =
    ((F.rightDerivedFunctorPlusSingleModelIso V I 0).hom ≫
      (F.rightDerivedZeroIsoSelf).hom.app V) ≫ F.map projection
  rw [← Category.assoc, h, Category.assoc, hz, ← Category.assoc]

theorem derivedProjection_first : derivedProjection firstClass = firstClass := by
  apply AddCommGrpCat.injective_of_mono comparison.hom
  have h := ConcreteCategory.congr_hom derivedProjection_comparison firstClass
  simpa only [firstClass_readout, projection_first] using h

theorem derivedProjection_second : derivedProjection secondClass = 0 := by
  apply AddCommGrpCat.injective_of_mono comparison.hom
  have h := ConcreteCategory.congr_hom derivedProjection_comparison secondClass
  simpa only [secondClass_readout, projection_second, map_zero] using h

theorem derivedProjection_nonzero : derivedProjection ≠ 0 := by
  intro h
  have hx := ConcreteCategory.congr_hom h firstClass
  simp [derivedProjection_first] at hx
  exact firstClass_nonzero hx

theorem derivedProjection_not_mono : ¬ Mono derivedProjection := by
  intro h
  letI : Mono derivedProjection := h
  have hi := AddCommGrpCat.injective_of_mono derivedProjection
  have hz : derivedProjection secondClass = derivedProjection 0 := by
    rw [derivedProjection_second, map_zero]
  exact secondClass_nonzero (hi hz)

abbrev AH := (HomotopyCategory.Plus.quotient C).obj A
abbrev IH := (HomotopyCategory.Plus.quotient C).obj I.plusCocomplex

local instance : A.obj.IsKInjective := by
  letI : ∀ n : ℤ, Injective (A.obj.X n) := by
    intro n
    by_cases hn : n = 0
    · subst n
      simpa only [A, CochainComplex.Plus.singleZero, single_obj_X_self] using injectiveV
    · exact (isZero_single_obj_X (.up ℤ) 0 V n hn).injective
  letI : A.obj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact isZero_single_obj_X (.up ℤ) 0 V n (by omega)
  exact CochainComplex.isKInjective_of_injective A.obj 0

local instance : AH.obj.as.IsKInjective := by change A.obj.IsKInjective; infer_instance
local instance : IH.obj.as.IsKInjective := by
  change I.plusCocomplex.obj.IsKInjective
  exact I.plusCocomplex_isKInjective

def modelCoaugmentation : AH ⟶ IH := (HomotopyCategory.Plus.quotient C).map I.plusι

theorem modelCoaugmentation_quasiIso : HomotopyCategory.Plus.quasiIso C modelCoaugmentation := by
  change HomotopyCategory.Plus.quasiIso C ((HomotopyCategory.Plus.quotient C).map I.plusι)
  rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom,
    HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact I.plusι_quasiIso

def canonicalProjectionModelMap : AH ⟶ IH :=
  HomotopyCategory.Plus.canonicalModelMap AH AH AH IH (𝟙 AH) (by
    exact (HomotopyCategory.Plus.quasiIso C).id_mem AH)
    modelCoaugmentation
    ((HomotopyCategory.Plus.quotient C).map
      ((CochainComplex.Plus.singleZeroFunctor (C := C)).map projection))

theorem canonicalProjectionModelMap_original :
    canonicalProjectionModelMap = (HomotopyCategory.Plus.quotient C).map
      ((CochainComplex.Plus.singleZeroFunctor (C := C)).map projection) ≫ modelCoaugmentation := by
  have h := HomotopyCategory.Plus.canonicalModelMap_square AH AH AH IH
    (𝟙 AH) ((HomotopyCategory.Plus.quasiIso C).id_mem AH) modelCoaugmentation
    ((HomotopyCategory.Plus.quotient C).map
      ((CochainComplex.Plus.singleZeroFunctor (C := C)).map projection))
  simpa only [Category.id_comp] using h

end RightDerivedRationalProjectionModels
