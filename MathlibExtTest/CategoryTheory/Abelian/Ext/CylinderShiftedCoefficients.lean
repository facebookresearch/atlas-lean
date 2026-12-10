/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.Ext.CylinderProjectiveComparison
import MathlibExt.Algebra.Homology.HomComplex.QuasiIsoActualInverse
import MathlibExt.Algebra.Homology.DerivedTensor.ScalarPeriodicResolution
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Nonisomorphic cylinder comparisons and odd shifted coefficients

The regular module's native self-resolution and its cylinder give
distinct actual comparison maps and a nonisomorphic quasi-isomorphism.
The arbitrary-coefficient transport applies to the nonflat R2 module
over R4, placed in degree one. Native coboundaries detect its nonzero
odd class. Over the integers a negative source comparison changes that
odd class to its distinct negative, before any characteristic reduction.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
open CategoryTheory.ProjectiveResolution CategoryTheory.Abelian
open ModuleCat.DerivedTensor

namespace MathlibExtTest.Ext.CylinderShiftedCoefficients

section Regular

variable (R : Type) [CommRing R]

private abbrev C := ModuleCat.{0} R
private abbrev U : C R := ModuleCat.of R R
private def P : ProjectiveResolution (U R) := ProjectiveResolution.self (U R)
private abbrev Q := (P R).cylinderResolution

private def zeroXIso : (P R).cochainComplex.X 0 ≅ U R :=
  (P R).cochainComplexXIso 0 0 rfl

private lemma regular_d_prev : (P R).cochainComplex.d (-1) 0 = 0 := by
  rw [(P R).cochainComplex_d (-1) 0 1 0 rfl rfl]
  simp only [P, ProjectiveResolution.self, HomologicalComplex.single_obj_d,
    Category.comp_zero, Category.zero_comp]

private lemma regular_d_next : (P R).cochainComplex.d 0 1 = 0 :=
  (CochainComplex.isZero_of_isStrictlyLE (P R).cochainComplex 0 1 (by omega)).eq_of_tgt _ _

variable {R} {M : C R}

private def betaCocycle (f : U R ⟶ M) :
    Cocycle (P R).cochainComplex ((singleFunctor (C R) 1).obj M) 1 :=
  Cocycle.toSingleMk ((zeroXIso R).hom ≫ f) rfl (-1) (by omega)
    (by rw [regular_d_prev]; exact Category.zero_comp)

private def betaClass (f : U R ⟶ M) :
    CohomologyClass (P R).cochainComplex ((singleFunctor (C R) 1).obj M) 1 :=
  CohomologyClass.mk (betaCocycle f)

private lemma betaClass_eq_zero_iff (f : U R ⟶ M) : betaClass f = 0 ↔ f = 0 := by
  rw [betaClass, betaCocycle, CohomologyClass.mk_eq_zero_iff,
    Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 rfl, regular_d_next]
  constructor
  · rintro ⟨g, hg⟩
    rw [Category.zero_comp] at hg
    apply (cancel_epi (zeroXIso R).hom).mp
    simpa only [Category.comp_zero] using hg.symm
  · rintro rfl
    refine ⟨0, ?_⟩
    simp only [Category.zero_comp, Category.comp_zero]

private lemma betaClass_sub (f g : U R ⟶ M) :
    betaClass (f - g) = betaClass f - betaClass g := by
  have h := Cocycle.toSingleMk_sub ((zeroXIso R).hom ≫ f) ((zeroXIso R).hom ≫ g)
    (rfl : (0 : ℤ) + 1 = 1) (-1) (by omega)
    (by rw [regular_d_prev]; exact Category.zero_comp)
    (by rw [regular_d_prev]; exact Category.zero_comp)
  simpa only [betaClass, betaCocycle, Preadditive.comp_sub, CohomologyClass.mk_sub] using
    congrArg CohomologyClass.mk h

private lemma betaClass_neg (f : U R ⟶ M) : betaClass (-f) = -betaClass f := by
  have h := Cocycle.toSingleMk_neg ((zeroXIso R).hom ≫ f)
    (rfl : (0 : ℤ) + 1 = 1) (-1) (by omega)
    (by rw [regular_d_prev]; exact Category.zero_comp)
  simpa only [betaClass, betaCocycle, Preadditive.comp_neg, CohomologyClass.mk_neg] using
    congrArg CohomologyClass.mk h

private lemma betaClass_injective : Function.Injective (betaClass : (U R ⟶ M) → _) := by
  intro f g h
  have hz : betaClass (f - g) = 0 := by rw [betaClass_sub, h, sub_self]
  exact sub_eq_zero.mp ((betaClass_eq_zero_iff (f - g)).mp hz)

private lemma betaClass_ne_zero (f : U R ⟶ M) (hf : f ≠ 0) : betaClass f ≠ 0 :=
  fun h => hf ((betaClass_eq_zero_iff f).mp h)

private def transportedClass (f : U R ⟶ M) :
    CohomologyClass (Q R).cochainComplex ((singleFunctor (C R) 1).obj M) 1 :=
  CohomologyClass.coefficientEquivOfQuasiIso (P R).cylinderInclusion₀.hom'
    (𝟙 ((singleFunctor (C R) 1).obj M)) 1 (betaClass f)

private lemma transportedClass_projection (f : U R ⟶ M) :
    transportedClass f = CohomologyClass.mk
      ((betaCocycle f).precomp (P R).cylinderProjection.hom') := by
  rw [transportedClass, CohomologyClass.coefficientEquivOfQuasiIso_target_id,
    CohomologyClass.sourceEquivOfQuasiIso_apply,
    inverseClass_eq_reverse_comparison (P R).cylinderInclusion₀ (P R).cylinderProjection]
  exact CohomologyClass.precomp_mk (betaCocycle f) (P R).cylinderProjection.hom'

private lemma transportedClass_ne_zero (f : U R ⟶ M) (hf : f ≠ 0) :
    transportedClass f ≠ 0 := by
  intro h
  apply betaClass_ne_zero f hf
  apply (CohomologyClass.coefficientEquivOfQuasiIso (P R).cylinderInclusion₀.hom'
    (𝟙 ((singleFunctor (C R) 1).obj M)) 1).injective
  simpa only [map_zero] using h

private lemma transportedClass_ne_neg (f : U R ⟶ M) (hf : f ≠ -f) :
    transportedClass f ≠ -transportedClass f := by
  intro h
  have hc : betaClass f = -betaClass f := by
    apply (CohomologyClass.coefficientEquivOfQuasiIso (P R).cylinderInclusion₀.hom'
      (𝟙 ((singleFunctor (C R) 1).obj M)) 1).injective
    simpa only [map_neg] using h
  have hd : betaClass f = betaClass (-f) := by rw [betaClass_neg]; exact hc
  exact hf (betaClass_injective hd)

private lemma cylinder_projection_not_iso (hP : (𝟙 ((P R).complex.X 0)) ≠ 0) :
    ¬ IsIso (P R).cylinderProjection.hom := by
  intro h
  letI := h
  exact (P R).cylinder_projection_not_mono hP inferInstance

private lemma two_transports_equal (f : U R ⟶ M) :
    CohomologyClass.coefficientEquivOfQuasiIso (P R).cylinderInclusion₀.hom'
        (𝟙 ((singleFunctor (C R) 1).obj M)) 1 (betaClass f) =
      CohomologyClass.coefficientEquivOfQuasiIso (P R).cylinderInclusion₁.hom'
        (𝟙 ((singleFunctor (C R) 1).obj M)) 1 (betaClass f) := by
  rw [CohomologyClass.coefficientEquivOfQuasiIso_target_id,
    CohomologyClass.coefficientEquivOfQuasiIso_target_id]
  exact sourceQuasiIsoTransport_comparison_independent
    (P R).cylinderInclusion₀ (P R).cylinderInclusion₁ (betaClass f)

end Regular

private abbrev R4 := ZMod 4
private def reduction : R4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
private instance coefficientModule : Module R4 (ZMod 2) := Module.compHom (ZMod 2) reduction
private abbrev M4 : ModuleCat R4 := ModuleCat.of R4 (ZMod 2)

private def reductionMap : U R4 ⟶ M4 := ModuleCat.ofHom
  { toFun := reduction
    map_add' := map_add reduction
    map_smul' a x := by
      change reduction (a * x) = reduction a * reduction x
      exact map_mul reduction a x }

private lemma reductionMap_ne_zero : reductionMap ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : R4)
  change reduction 1 = 0 at hv
  rw [map_one] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

private lemma regular_four_nonzero : (𝟙 ((P R4).complex.X 0)) ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : R4)
  change (1 : R4) = 0 at hv
  exact (by decide : (1 : R4) ≠ 0) hv

private lemma coefficient_not_flat : ¬ Module.Flat R4 M4 := by
  apply not_flat_of_scalar_periodic (2 : R4)
    (by decide : ∀ x : R4, 2 * x = 0 → ∃ y : R4, 2 * y = x) M4
  intro x
  change reduction 2 * x = 0
  rw [show reduction (2 : R4) = 0 by decide, zero_mul]

private abbrev UZ : ModuleCat ℤ := ModuleCat.of ℤ ℤ

private lemma integer_id_ne_neg : (𝟙 UZ) ≠ -(𝟙 UZ) := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change (1 : ℤ) = -1 at hv
  norm_num at hv

private lemma integer_id_ne_zero : (𝟙 UZ) ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change (1 : ℤ) = 0 at hv
  norm_num at hv

example : ¬ Module.Flat R4 M4 ∧ betaClass reductionMap ≠ 0 :=
  ⟨coefficient_not_flat, betaClass_ne_zero reductionMap reductionMap_ne_zero⟩

example : QuasiIso (P R4).cylinderProjection.hom ∧ ¬ IsIso (P R4).cylinderProjection.hom :=
  ⟨inferInstance, cylinder_projection_not_iso R4 regular_four_nonzero⟩

example : (P R4).cylinderInclusion₀.hom ≠ (P R4).cylinderInclusion₁.hom :=
  (P R4).cylinder_inclusions_ne regular_four_nonzero

example : transportedClass reductionMap ≠ 0 ∧ transportedClass reductionMap =
    CohomologyClass.mk ((betaCocycle reductionMap).precomp (P R4).cylinderProjection.hom') :=
  ⟨transportedClass_ne_zero reductionMap reductionMap_ne_zero,
    transportedClass_projection reductionMap⟩

example : CohomologyClass.coefficientEquivOfQuasiIso (P R4).cylinderInclusion₀.hom'
      (𝟙 ((singleFunctor (C R4) 1).obj M4)) 1 (betaClass reductionMap) =
    CohomologyClass.coefficientEquivOfQuasiIso (P R4).cylinderInclusion₁.hom'
      (𝟙 ((singleFunctor (C R4) 1).obj M4)) 1 (betaClass reductionMap) :=
  two_transports_equal reductionMap

example : (CohomologyClass.coefficientEquivOfQuasiIso (P R4).cylinderInclusion₀.hom'
    (𝟙 ((singleFunctor (C R4) 1).obj M4)) 1).symm (transportedClass reductionMap) =
      betaClass reductionMap :=
  (CohomologyClass.coefficientEquivOfQuasiIso (P R4).cylinderInclusion₀.hom'
    (𝟙 ((singleFunctor (C R4) 1).obj M4)) 1).symm_apply_apply _

example : transportedClass (𝟙 UZ) ≠ 0 ∧ transportedClass (𝟙 UZ) ≠ -transportedClass (𝟙 UZ) :=
  ⟨transportedClass_ne_zero (𝟙 UZ) integer_id_ne_zero,
    transportedClass_ne_neg (𝟙 UZ) integer_id_ne_neg⟩

example : CohomologyClass.coefficientEquivOfQuasiIso (-(P ℤ).cylinderInclusion₀.hom')
      (𝟙 ((singleFunctor (C ℤ) 1).obj UZ)) 1 (betaClass (𝟙 UZ)) = -transportedClass (𝟙 UZ) ∧
    CohomologyClass.coefficientEquivOfQuasiIso (-(P ℤ).cylinderInclusion₀.hom')
      (𝟙 ((singleFunctor (C ℤ) 1).obj UZ)) 1 (betaClass (𝟙 UZ)) ≠ transportedClass (𝟙 UZ) := by
  have h := CohomologyClass.coefficientEquivOfQuasiIso_neg_source (P ℤ).cylinderInclusion₀.hom'
    (𝟙 ((singleFunctor (C ℤ) 1).obj UZ)) 1 (betaClass (𝟙 UZ))
  constructor
  · exact h
  · rw [h]
    exact Ne.symm (transportedClass_ne_neg (𝟙 UZ) integer_id_ne_neg)

end MathlibExtTest.Ext.CylinderShiftedCoefficients
