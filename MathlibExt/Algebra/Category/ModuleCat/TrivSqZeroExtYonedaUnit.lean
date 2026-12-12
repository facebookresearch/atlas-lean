/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtSignedUnitLift
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom
public meta import Lean.Elab.Tactic.Omega

/-!
# The degree-one Yoneda action of the periodic residue resolution

For a commutative ring `k`, let `A` be the lifted residue of `TrivSqZeroExt k k`. Its
degree-one unit class is `P.extMk` of the quotient augmentation. The signed resolution
lift has coefficient `(-1)^n` from degree `-(n+1)` to degree `-n`.

Composition with this unit sends a degree-`n` coefficient class to the degree-`n+1` class
multiplied by `(-1)^n`. The product formula follows from the shifted cocycle
representatives, augmentation identities and localization. For quotient-restricted
coefficient modules the unit action is bijective in every nonnegative degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex.HomComplex Opposite
open scoped ModuleCat.Algebra

universe w u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "C" => ModuleCat.{max u v} (TrivSqZeroExt k k)
local notation "P" => projectiveResolutionULift.{u, v} k
local notation "K" => P.cochainComplex
local notation "A" => residueULift.{u, v} k
local notation "QIso" => HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

/-- The cocycle corresponding to a term map used by `P.extMk`. -/
def projectiveTermCocycle (Y : C) (n : ℕ) (f : regularULift.{u, v} k ⟶ Y)
    (hf : differentialULift.{u, v} k ≫ f = 0) :
    Cocycle K ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ) :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-n) n rfl).hom ≫ f)
    (by omega) (-(n + 1 : ℤ)) (by omega) (by
      simp [P.cochainComplex_d (-(n + 1 : ℤ)) (-n) (n + 1) n rfl rfl,
        projectiveResolutionULift_d, Category.assoc, hf])

theorem projectiveTermCocycle_v (Y : C) (n : ℕ) (f : regularULift.{u, v} k ⟶ Y)
    (hf : differentialULift.{u, v} k ≫ f = 0) :
    (projectiveTermCocycle k Y n f hf : Cochain _ _ _).v (-n) 0 (by omega) =
      (P.cochainComplexXIso (-n) n rfl).hom ≫ f ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv := by
  exact Cochain.toSingleMk_v _ _

/-- Multiplying a term map by its degree sign preserves the cocycle condition. -/
theorem signedTerm_condition (Y : C) (n : ℕ) (f : regularULift.{u, v} k ⟶ Y)
    (hf : differentialULift.{u, v} k ≫ f = 0) :
    differentialULift.{u, v} k ≫
        (scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) ≫ f) = 0 := by
  rw [← scalarRegularMapULift_differential_assoc, hf, comp_zero]

/-- Composing the signed unit cocycle with a term cocycle gives its signed term representative. -/
theorem signedUnit_comp_projectiveTermCocycle (Y : C) (n : ℕ)
    (f : regularULift.{u, v} k ⟶ Y) (hf : differentialULift.{u, v} k ≫ f = 0) :
    (signedUnitCocycle.{u, v} k).comp (projectiveTermCocycle k Y n f hf) (by omega) =
      projectiveTermCocycle k Y (n + 1)
        (scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) ≫ f)
        (signedTerm_condition k Y n f hf) := by
  apply Subtype.ext
  let e := Cochain.toSingleEquiv (K := K) (X := Y)
    (p := -(n + 1 : ℤ)) (q := 0) (n := (n + 1 : ℤ)) (by omega)
  apply e.injective
  change e ((signedUnitCochain.{u, v} k).comp
      (projectiveTermCocycle k Y n f hf : Cochain _ _ _) (by omega)) =
    e (e.symm ((P.cochainComplexXIso (-(n + 1 : ℤ)) (n + 1) rfl).hom ≫
      scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) ≫ f))
  rw [e.apply_symm_apply]
  change ((signedUnitCochain.{u, v} k).comp
      (projectiveTermCocycle k Y n f hf : Cochain _ _ _) (by omega)).v
      (-(n + 1 : ℤ)) 0 (by omega) ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom = _
  rw [Cochain.comp_v _ _ _ (-(n + 1 : ℤ)) (-n) 0 (by omega) (by omega),
    signedUnitCochain_v_negative k n, projectiveTermCocycle_v]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

section ExtUniverse

variable [HasExt.{w} C]

/-- The degree-one Ext class of the residue quotient augmentation. -/
def yonedaUnit.{w, u, v} : Ext.{w} A A 1 :=
  P.extMk (n := 1) (quotientAugmentationULift.{u, v} k) 2 rfl (by
    rw [projectiveResolutionULift_d]
    exact differentialULift_comp_quotientAugmentationULift k)

theorem yonedaUnit_cohomologyClass :
    P.extEquivCohomologyClass (yonedaUnit.{w, u, v} k) =
      CohomologyClass.mk (unitAugmentationCocycle.{u, v} k) := by
  dsimp only [yonedaUnit]
  rw [P.extEquivCohomologyClass_extMk]
  rfl

private theorem differential_precompose_residue (f : regularULift.{u, v} k ⟶ A) :
    differentialULift.{u, v} k ≫ f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  cases r with
  | up r =>
      change f (ULift.up (differential k r)) = 0
      change f ((TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) •
        (ULift.up r : regularULift.{u, v} k)) = 0
      rw [f.hom.map_smul]
      cases f (ULift.up r) with
      | up a => exact residueULift_epsilon_smul k a

/-- Over a nontrivial commutative ring, the degree-one residue unit class is nonzero. -/
theorem yonedaUnit_ne_zero [Nontrivial k] : yonedaUnit.{w, u, v} k ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff (n := 1)
    (quotientAugmentationULift.{u, v} k) 2 rfl
    (by simpa only [projectiveResolutionULift_d] using
      differentialULift_comp_quotientAugmentationULift k) 0 rfl).1 h
  have hg0 : P.complex.d 1 0 ≫ g = 0 := by
    rw [projectiveResolutionULift_d]
    exact differential_precompose_residue k g
  have hq : quotientAugmentationULift.{u, v} k = 0 := hg.symm.trans hg0
  have h1 := congrArg (fun f : regularULift.{u, v} k ⟶ A =>
    (f (ULift.up (1 : TrivSqZeroExt k k))).down) hq
  have hk : (1 : k) = 0 := by simpa [quotientAugmentationULift_apply] using h1
  exact one_ne_zero hk

/-- The cohomology class defining `P.extMk` is the term cocycle in its negative resolution degree. -/
theorem extMk_cohomologyClass (Y : C) (n : ℕ) (f : regularULift.{u, v} k ⟶ Y)
    (hf : differentialULift.{u, v} k ≫ f = 0) :
    P.extEquivCohomologyClass
        (P.extMk (n := n) f (n + 1) rfl (by simpa only [projectiveResolutionULift_d] using hf)) =
      CohomologyClass.mk (projectiveTermCocycle k Y n f hf) := by
  rw [P.extEquivCohomologyClass_extMk]
  rfl

/-- The shifted-Hom representative of an Ext class agrees with its projective class precomposed
by the augmentation. -/
theorem projectiveClass_toSmallShiftedHom (Y : C) (n : ℕ) (α : Ext.{w} A Y n) :
    (P.extEquivCohomologyClass α).toSmallShiftedHom =
      (SmallShiftedHom.mk₀ QIso 0 rfl P.π').comp α (by omega) := by
  exact (CohomologyClass.equivOfIsKProjective
    (K := K) (L := (CochainComplex.singleFunctor C 0).obj Y) (n := (n : ℤ))).apply_symm_apply _

/-- Localization transports cocycle composition to composition of shifted morphisms. -/
theorem localCocycle_comp (Y : C) (n : ℕ) (γ : Cocycle K K 1)
    (ξ : Cocycle K ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)) :
    (CohomologyClass.mk γ).toSmallShiftedHom.comp
        (CohomologyClass.mk ξ).toSmallShiftedHom (by omega) =
      (CohomologyClass.mk (γ.comp ξ (by omega))).toSmallShiftedHom := by
  letI := HasDerivedCategory.standard C
  apply (SmallShiftedHom.equiv QIso DerivedCategory.Q).injective
  rw [SmallShiftedHom.equiv_comp, CohomologyClass.equiv_toSmallShiftedHom_mk,
    CohomologyClass.equiv_toSmallShiftedHom_mk, ← ShiftedHom.map_comp,
    Cocycle.shiftedHomComp_equivHomShift_symm, Equiv.apply_symm_apply,
    CohomologyClass.equiv_toSmallShiftedHom_mk]

/-- Postcomposing the localized signed unit with the augmentation gives the localized quotient
cocycle. -/
theorem localSignedUnit_postcomp :
    (CohomologyClass.mk ((signedUnitCocycle.{u, v} k).postcomp P.π')).toSmallShiftedHom =
      (CohomologyClass.mk (signedUnitCocycle.{u, v} k)).toSmallShiftedHom.comp
        (SmallShiftedHom.mk₀ QIso 0 rfl P.π') (by omega) := by
  letI := HasDerivedCategory.standard C
  apply (SmallShiftedHom.equiv QIso DerivedCategory.Q).injective
  rw [CohomologyClass.equiv_toSmallShiftedHom_mk, SmallShiftedHom.equiv_comp,
    CohomologyClass.equiv_toSmallShiftedHom_mk, SmallShiftedHom.equiv_mk₀,
    Cocycle.equivHomShift_symm_postcomp,
    ← ShiftedHom.comp_mk₀ _ 0 rfl P.π', ShiftedHom.map_comp, ShiftedHom.map_mk₀]

/-- The localized shifted augmentation identifies the degree-one Yoneda unit. -/
theorem localYonedaUnit_augmentation :
    (SmallShiftedHom.mk₀ QIso 0 rfl P.π').comp (yonedaUnit.{w, u, v} k) (by omega) =
      (CohomologyClass.mk (signedUnitCocycle.{u, v} k)).toSmallShiftedHom.comp
        (SmallShiftedHom.mk₀ QIso 0 rfl P.π') (by omega) := by
  rw [← projectiveClass_toSmallShiftedHom, yonedaUnit_cohomologyClass,
    ← signedUnitCocycle_postcomp_augmentation, localSignedUnit_postcomp]

/-- Yoneda composition with the degree-one unit is represented by the signed term map. -/
theorem yonedaUnit_comp_extMk (Y : C) (n : ℕ) (f : regularULift.{u, v} k ⟶ Y)
    (hf : differentialULift.{u, v} k ≫ f = 0) :
    (yonedaUnit.{w, u, v} k).comp
        (P.extMk (n := n) f (n + 1) rfl (by simpa only [projectiveResolutionULift_d] using hf))
        (by omega) =
      P.extMk (n := n + 1) (scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) ≫ f)
        (n + 2) rfl (by
          simpa only [projectiveResolutionULift_d] using signedTerm_condition k Y n f hf) := by
  let ξ := projectiveTermCocycle k Y n f hf
  let α := P.extMk (n := n) f (n + 1) rfl
    (by simpa only [projectiveResolutionULift_d] using hf)
  let a : SmallShiftedHom.{w} QIso K K 1 :=
    (CohomologyClass.mk (signedUnitCocycle.{u, v} k)).toSmallShiftedHom
  let b : SmallShiftedHom.{w} QIso K ((CochainComplex.singleFunctor C 0).obj A) 0 :=
    SmallShiftedHom.mk₀ QIso 0 rfl P.π'
  apply P.extEquivCohomologyClass.injective
  apply (CohomologyClass.equivOfIsKProjective
    (K := K) (L := (CochainComplex.singleFunctor C 0).obj Y) (n := (n + 1 : ℤ))).injective
  change (P.extEquivCohomologyClass ((yonedaUnit.{w, u, v} k).comp α (by omega))).
      toSmallShiftedHom = _
  rw [projectiveClass_toSmallShiftedHom]
  change b.comp ((yonedaUnit.{w, u, v} k).comp α (by omega)) (by omega) = _
  calc
    b.comp ((yonedaUnit.{w, u, v} k).comp α (by omega)) (by omega) =
        (b.comp (yonedaUnit.{w, u, v} k) (by omega)).comp α (by omega) :=
      (SmallShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)).symm
    _ = (a.comp b (by omega)).comp α (by omega) := by
      rw [localYonedaUnit_augmentation]
    _ = a.comp (b.comp α (by omega)) (by omega) :=
      SmallShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)
    _ = a.comp (CohomologyClass.mk ξ).toSmallShiftedHom (by omega) := by
      rw [← projectiveClass_toSmallShiftedHom, extMk_cohomologyClass]
    _ = (CohomologyClass.mk ((signedUnitCocycle.{u, v} k).comp ξ (by omega))).
        toSmallShiftedHom := localCocycle_comp k Y n _ ξ
    _ = (CohomologyClass.mk (projectiveTermCocycle k Y (n + 1)
        (scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) ≫ f)
        (signedTerm_condition k Y n f hf))).toSmallShiftedHom := by
      rw [signedUnit_comp_projectiveTermCocycle]
    _ = _ := by rw [extMk_cohomologyClass]

/-- Composing the degree-one unit with a coefficient class in degree `n` multiplies its
representative by `(-1)^n`. -/
theorem yonedaUnit_comp_valueClass (V : ModuleCat.{max u v} k) (n : ℕ) (x : V) :
    (yonedaUnit.{w, u, v} k).comp (residueValueClass.{w} k V n x) (by omega) =
      residueValueClass k V (n + 1) (((-1 : k) ^ n) • x) := by
  dsimp only [residueValueClass]
  rw [yonedaUnit_comp_extMk]
  congr 1
  apply (regularHomEquiv k V).injective
  rw [regularHomEquiv_sourceScalar]
  simp only [LinearEquiv.apply_symm_apply]

/-- Evaluation reads Yoneda composition with the unit as multiplication of the coefficient value
by `(-1)^n`. -/
theorem yonedaUnit_comp_readout (V : ModuleCat.{max u v} k) (n : ℕ)
    (α : Ext.{w} A ((residueFunctor k).obj V) n) :
    residueExtEquivOfHasExt k V (n + 1) ((yonedaUnit.{w, u, v} k).comp α (by omega)) =
      ((-1 : k) ^ n) • residueExtEquivOfHasExt k V n α := by
  obtain ⟨x, rfl⟩ := residueValueClass_surjective k V n α
  rw [yonedaUnit_comp_valueClass]
  simp only [residueExtEquivOfHasExt_valueClass]

/-- The computed sign is involutive over every commutative ring. -/
theorem yonedaSign_smul_involutive (V : ModuleCat.{max u v} k) (n : ℕ) (x : V) :
    ((-1 : k) ^ n) • (((-1 : k) ^ n) • x) = x := by
  have hc : ((-1 : k) ^ n) * ((-1 : k) ^ n) = 1 := by
    rw [← mul_pow]
    simp
  rw [smul_smul, hc, one_smul]

/-- Yoneda composition with the degree-one unit is bijective for quotient-restricted
coefficients in every nonnegative degree. -/
theorem yonedaUnit_action_bijective (V : ModuleCat.{max u v} k) (n : ℕ) :
    Function.Bijective (Ext.precompOfLinear (yonedaUnit.{w, u, v} k) k
      ((residueFunctor k).obj V) (show 1 + n = n + 1 by omega)) := by
  constructor
  · intro α β h
    apply (residueExtEquivOfHasExt k V n).injective
    have hr := congrArg (residueExtEquivOfHasExt k V (n + 1)) h
    change residueExtEquivOfHasExt k V (n + 1)
        ((yonedaUnit.{w, u, v} k).comp α (by omega)) =
      residueExtEquivOfHasExt k V (n + 1)
        ((yonedaUnit.{w, u, v} k).comp β (by omega)) at hr
    simp only [yonedaUnit_comp_readout] at hr
    have hi := congrArg (fun x : V => ((-1 : k) ^ n) • x) hr
    simpa only [yonedaSign_smul_involutive] using hi
  · intro β
    refine ⟨(residueExtEquivOfHasExt k V n).symm
      (((-1 : k) ^ n) • residueExtEquivOfHasExt k V (n + 1) β), ?_⟩
    apply (residueExtEquivOfHasExt k V (n + 1)).injective
    change residueExtEquivOfHasExt k V (n + 1)
        ((yonedaUnit.{w, u, v} k).comp
          ((residueExtEquivOfHasExt k V n).symm _) (by omega)) =
      residueExtEquivOfHasExt k V (n + 1) β
    rw [yonedaUnit_comp_readout, LinearEquiv.apply_symm_apply]
    exact yonedaSign_smul_involutive k V n _

/-- The degree-one Yoneda unit gives a linear equivalence between consecutive residue Ext groups
with quotient-restricted coefficients. -/
def yonedaUnitActionEquiv (V : ModuleCat.{max u v} k) (n : ℕ) :
    Ext.{w} A ((residueFunctor k).obj V) n ≃ₗ[k]
      Ext.{w} A ((residueFunctor k).obj V) (n + 1) :=
  LinearEquiv.ofBijective (Ext.precompOfLinear (yonedaUnit.{w, u, v} k) k
    ((residueFunctor k).obj V) (show 1 + n = n + 1 by omega))
    (yonedaUnit_action_bijective k V n)

theorem yonedaUnitActionEquiv_apply (V : ModuleCat.{max u v} k) (n : ℕ)
    (α : Ext.{w} A ((residueFunctor k).obj V) n) :
    yonedaUnitActionEquiv k V n α = (yonedaUnit.{w, u, v} k).comp α (by omega) := rfl

end ExtUniverse

end ModuleCat.TrivSqZeroExtPeriodic
