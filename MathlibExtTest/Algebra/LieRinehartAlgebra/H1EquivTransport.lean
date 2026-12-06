/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.H1EquivTransport

/-! A nontrivial coefficient swap on first cohomology with zero anchor. -/

open CategoryTheory LieRinehartCohomology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev A := ℚ × ℚ

@[simp] private lemma bracket_zero (x y : A) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]

local instance : LieRinehartRing A A where
  lie_smul_eq_mul' := by intros; simp only [bracket_zero, mul_zero]
  leibniz_mul_right' := by intros; simp only [bracket_zero, smul_zero, zero_mul, add_zero]
  leibniz_smul_right' := by intros; simp only [bracket_zero, smul_zero, zero_smul, add_zero]

local instance : LieRinehartAlgebra ℚ A A where
  smul_lie := by intros; simp
  lie_smul := by intros; simp

private def swapCoeffs : A ≃ₐ[ℚ] A where
  toFun a := (a.2, a.1)
  invFun a := (a.2, a.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def swapLie : LieRinehartAlgebra.Equiv swapCoeffs A A where
  toLieEquiv :=
    { swapCoeffs.toLinearEquiv with
      map_lie' := by
        intros
        simp only [bracket_zero]
        rfl }
  map_coeff_smul' a x := by
    change swapCoeffs (a * x) = swapCoeffs a * swapCoeffs x
    exact map_mul _ _ _
  map_anchor' := by intros; simp only [bracket_zero, map_zero]

private abbrev weightedForm (a : A) : OneCochain A A := a • LinearMap.id

private lemma closed (α : OneCochain A A) : d₁₂ ℚ α = 0 := by
  apply twoCochain_ext
  intro x y
  simp only [d₁₂_apply, bracket_zero, map_zero, sub_zero, zero_apply]

private abbrev weightedClass (a : A) : lowDegreeH1 ℚ (A := A) (L := A) :=
  h1Class (weightedForm a) (closed _)

private abbrev leftWeight : A := (1, 0)
private abbrev rightWeight : A := (0, 1)

example : swapCoeffs leftWeight = rightWeight ∧ leftWeight ≠ rightWeight := by
  refine ⟨rfl, ?_⟩
  intro h
  have := congrArg Prod.fst h
  norm_num at this

example : swapLie.h1LinearEquiv (weightedClass leftWeight) = weightedClass rightWeight := by
  rw [swapLie.h1LinearEquiv_h1Class]
  congr 1
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := swapLie.toLieEquiv.surjective x
  change swapLie.oneCochainLinearEquiv (weightedForm leftWeight) (swapLie y) = _
  rw [LieRinehartAlgebra.Equiv.oneCochainLinearEquiv_apply, swapLie.inverse_apply_apply]
  rfl

example : swapLie.h1LinearEquiv.symm (weightedClass rightWeight) = weightedClass leftWeight := by
  rw [swapLie.h1LinearEquiv_symm_h1Class]
  congr 1
  apply LinearMap.ext
  intro x
  rw [LieRinehartAlgebra.Equiv.oneCochainLinearEquiv_symm_apply]
  rfl

example : weightedClass leftWeight ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (h1Class_eq_zero_iff (weightedForm leftWeight) (closed _)).mp h
  have he := DFunLike.congr_fun ha (1 : A)
  rw [d₀₁_apply, bracket_zero] at he
  have hleft := congrArg Prod.fst he
  norm_num at hleft

example : weightedClass rightWeight ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (h1Class_eq_zero_iff (weightedForm rightWeight) (closed _)).mp h
  have he := DFunLike.congr_fun ha (1 : A)
  rw [d₀₁_apply, bracket_zero] at he
  have hright := congrArg Prod.snd he
  norm_num at hright

example : weightedClass leftWeight ≠ weightedClass rightWeight := by
  let S := lowDegreeShortComplex ℚ (A := A) (L := A)
  have hf : S.f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    change d₀₁ ℚ a.down x = 0
    rw [d₀₁_apply, bracket_zero]
  have := ShortComplex.isIso_homologyπ S hf
  intro h
  change S.homologyπ (ofClosed (weightedForm leftWeight) (closed _)) =
    S.homologyπ (ofClosed (weightedForm rightWeight) (closed _)) at h
  have hc := (ModuleCat.mono_iff_injective S.homologyπ).1 inferInstance h
  have hforms := congrArg (fun z : S.cycles ↦ S.iCycles z) hc
  rw [iCycles_ofClosed, iCycles_ofClosed] at hforms
  change weightedForm leftWeight = weightedForm rightWeight at hforms
  have he := DFunLike.congr_fun hforms (1 : A)
  have hleft := congrArg Prod.fst he
  norm_num at hleft
