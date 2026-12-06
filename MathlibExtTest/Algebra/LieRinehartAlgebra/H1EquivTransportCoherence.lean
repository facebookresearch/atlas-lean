/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.H1EquivTransportCoherence

/-! Noncommuting coefficient permutations on first cohomology. -/

open CategoryTheory LieRinehartCohomology LieRinehartAlgebra.Equiv

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Coeff := ℚ × ℚ × ℚ

@[simp] private lemma bracket_zero (x y : Coeff) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]

local instance : LieRinehartRing Coeff Coeff where
  lie_smul_eq_mul' := by intros; simp only [bracket_zero, mul_zero]
  leibniz_mul_right' := by intros; simp only [bracket_zero, smul_zero, zero_mul, add_zero]
  leibniz_smul_right' := by intros; simp only [bracket_zero, smul_zero, zero_smul, add_zero]

local instance : LieRinehartAlgebra ℚ Coeff Coeff where
  smul_lie := by intros; simp only [bracket_zero, smul_zero]
  lie_smul := by intros; simp only [bracket_zero, smul_zero]

private def swap12 : Coeff ≃ₐ[ℚ] Coeff where
  toFun value := (value.2.1, value.1, value.2.2)
  invFun value := (value.2.1, value.1, value.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def swap23 : Coeff ≃ₐ[ℚ] Coeff where
  toFun value := (value.1, value.2.2, value.2.1)
  invFun value := (value.1, value.2.2, value.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def permuteLie (σ : Coeff ≃ₐ[ℚ] Coeff) : LieRinehartAlgebra.Equiv σ Coeff Coeff where
  toLieEquiv :=
    { σ.toLinearEquiv with
      map_lie' := by
        intros
        simp only [bracket_zero]
        exact map_zero σ }
  map_coeff_smul' a x := map_mul σ a x
  map_anchor' := by intros; simp only [bracket_zero, map_zero]

private abbrev weightForm (a : Coeff) : OneCochain Coeff Coeff := a • LinearMap.id

private lemma closed (α : OneCochain Coeff Coeff) : d₁₂ ℚ α = 0 := by
  apply twoCochain_ext
  intro x y
  simp only [d₁₂_apply, bracket_zero, map_zero, sub_zero, zero_apply]

private def weightClass (a : Coeff) : lowDegreeH1 ℚ (A := Coeff) (L := Coeff) :=
  h1Class (weightForm a) (closed _)

private lemma weightClass_injective : Function.Injective weightClass := by
  let S := lowDegreeShortComplex ℚ (A := Coeff) (L := Coeff)
  have hf : S.f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    change d₀₁ ℚ a.down x = 0
    rw [d₀₁_apply, bracket_zero]
  have := ShortComplex.isIso_homologyπ S hf
  intro a b hab
  change S.homologyπ (ofClosed (weightForm a) (closed _)) =
    S.homologyπ (ofClosed (weightForm b) (closed _)) at hab
  have hc := (ModuleCat.mono_iff_injective S.homologyπ).1 inferInstance hab
  have hforms := congrArg (fun z : S.cycles ↦ S.iCycles z) hc
  rw [iCycles_ofClosed, iCycles_ofClosed] at hforms
  change weightForm a = weightForm b at hforms
  simpa using DFunLike.congr_fun hforms (1 : Coeff)

private lemma transport_weightClass (σ : Coeff ≃ₐ[ℚ] Coeff) (a : Coeff) :
    (permuteLie σ).h1LinearEquiv (weightClass a) = weightClass (σ a) := by
  unfold weightClass
  rw [h1LinearEquiv_h1Class]
  congr 1
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (permuteLie σ).toLieEquiv.surjective x
  change (permuteLie σ).oneCochainLinearEquiv (weightForm a) ((permuteLie σ) y) = _
  rw [oneCochainLinearEquiv_apply, inverse_apply_apply]
  change σ (a * y) = σ a * σ y
  exact map_mul σ a y

private abbrev e₁ : Coeff := (1, 0, 0)
private abbrev e₂ : Coeff := (0, 1, 0)
private abbrev e₃ : Coeff := (0, 0, 1)

private lemma weightClass_ne_zero {a : Coeff} (ha : a ≠ 0) : weightClass a ≠ 0 := by
  intro h
  obtain ⟨b, hb⟩ := (h1Class_eq_zero_iff (weightForm a) (closed _)).mp h
  have he := DFunLike.congr_fun hb (1 : Coeff)
  rw [d₀₁_apply, bracket_zero] at he
  exact ha (by simpa using he.symm)

example : weightClass e₂ ≠ 0 ∧ weightClass e₃ ≠ 0 := by
  constructor <;> apply weightClass_ne_zero
  · intro h
    have he := congrArg (fun a : Coeff ↦ a.2.1) h
    norm_num at he
  · intro h
    have he := congrArg (fun a : Coeff ↦ a.2.2) h
    norm_num at he

-- Forward transport follows the order of the coefficient permutations.
example : ((permuteLie swap12).trans (permuteLie swap23)).h1LinearEquiv (weightClass e₁) =
    weightClass e₃ := by
  rw [h1LinearEquiv_trans, LinearEquiv.trans_apply, transport_weightClass, transport_weightClass]
  rfl

example : ((permuteLie swap23).trans (permuteLie swap12)).h1LinearEquiv (weightClass e₁) =
    weightClass e₂ := by
  rw [h1LinearEquiv_trans, LinearEquiv.trans_apply, transport_weightClass, transport_weightClass]
  rfl

example : weightClass e₃ ≠ weightClass e₂ := by
  intro h
  have he := congrArg (fun a : Coeff ↦ a.2.2) (weightClass_injective h)
  norm_num at he

example : (permuteLie swap12).inverse.h1LinearEquiv
    ((permuteLie swap12).h1LinearEquiv (weightClass e₁)) = weightClass e₁ := by
  rw [h1LinearEquiv_inverse, LinearEquiv.symm_apply_apply]

example : (LieRinehartAlgebra.Equiv.refl (R := ℚ) (A₁ := Coeff) (L₁ := Coeff)).h1LinearEquiv
    (weightClass e₁) = weightClass e₁ := by
  rw [h1LinearEquiv_refl, LinearEquiv.refl_apply]
