/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.H1Pullback

/-! First cohomology of a rank-one Lie–Rinehart algebra with zero anchor. -/

open CategoryTheory LieRinehartCohomology
open scoped LieRing

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

@[simp] private lemma commutativeBracket (x y : ℚ) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]

local instance : LieRinehartRing ℚ ℚ where
  lie_smul_eq_mul' := by intros; simp
  leibniz_mul_right' := by intros; simp
  leibniz_smul_right' := by intros; simp

local instance : LieRinehartAlgebra ℚ ℚ ℚ where

private abbrev D := lowDegreeShortComplex ℚ (A := ℚ) (L := ℚ)

private lemma left_zero : D.f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change d₀₁ ℚ a.down x = 0
  simp

private lemma closed (α : OneCochain ℚ ℚ) : d₁₂ ℚ α = 0 := by
  apply twoCochain_ext
  intro x y
  simp

private abbrev form (c : ℚ) : OneCochain ℚ ℚ := c • LinearMap.id

private def scalarClass (c : ℚ) : lowDegreeH1 ℚ (A := ℚ) (L := ℚ) :=
  h1Class (form c) (closed _)

private lemma scalarClass_injective : Function.Injective scalarClass := by
  intro a b hab
  have := ShortComplex.isIso_homologyπ D left_zero
  change D.homologyπ (ofClosed (form a) (closed _)) =
    D.homologyπ (ofClosed (form b) (closed _)) at hab
  have hcycles := (ModuleCat.mono_iff_injective D.homologyπ).1 inferInstance hab
  have hval := congrArg (fun z : D.cycles ↦ D.iCycles z) hcycles
  rw [iCycles_ofClosed, iCycles_ofClosed] at hval
  change form a = form b at hval
  simpa using DFunLike.congr_fun hval (1 : ℚ)

private def scaling (c : ℚ) : LieRinehartAlgebra.Hom (AlgHom.id ℚ ℚ) ℚ ℚ where
  __ := form c
  map_lie' := by intros; simp
  apply_lie' := by intros; simp
  map_smul_apply' a x := by
    change c * (a * x) = a * (c * x)
    rw [mul_left_comm]

example : scaling 2 ≠ LieRinehartAlgebra.Hom.id := by
  intro h
  have e := congrArg (fun f : LieRinehartAlgebra.Hom (AlgHom.id ℚ ℚ) ℚ ℚ ↦ f 1) h
  change (2 : ℚ) * 1 = 1 at e
  norm_num at e

example : scalarClass 1 ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (h1Class_eq_zero_iff (form 1) (closed _)).1 h
  have ha' := DFunLike.congr_fun ha (1 : ℚ)
  simp at ha'

private lemma scaling_class (c t : ℚ) : (scaling c).pullbackH1 (scalarClass t) =
    scalarClass (t * c) := by
  unfold scalarClass
  rw [LieRinehartAlgebra.Hom.pullbackH1_h1Class _ _ (closed _) (closed _)]
  congr 1
  apply LinearMap.ext
  intro x
  rw [LieRinehartAlgebra.Hom.pullbackOne_apply]
  change t * (c * x) = t * c * x
  rw [mul_assoc]

-- The induced map on actual cohomology classes is not the identity.
example : (scaling 2).pullbackH1 (scalarClass 1) ≠ scalarClass 1 := by
  rw [scaling_class, one_mul]
  exact fun h ↦ by have e := scalarClass_injective h; norm_num at e

example : (LieRinehartAlgebra.Hom.id :
    LieRinehartAlgebra.Hom (AlgHom.id ℚ ℚ) ℚ ℚ).pullbackH1 (scalarClass 1) = scalarClass 1 := by
  rw [LieRinehartAlgebra.Hom.pullbackH1_id]
  rfl

example : (show LieRinehartAlgebra.Hom (AlgHom.id ℚ ℚ) ℚ ℚ from
      (scaling 2).comp (scaling 3)).pullbackH1 (scalarClass 1) = scalarClass 6 := by
  rw [LieRinehartAlgebra.Hom.pullbackH1_comp, ConcreteCategory.comp_apply,
    scaling_class, scaling_class]
  norm_num
