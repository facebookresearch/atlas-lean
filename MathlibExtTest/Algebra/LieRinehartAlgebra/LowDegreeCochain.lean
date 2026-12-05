/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.CochainTransport
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.ZMod.Basic

/-! Polynomial-coordinate and characteristic-two clients of the low-degree cochain maps. -/

open LieRinehartCohomology MvPolynomial
open scoped LieRing

noncomputable section

private abbrev P := MvPolynomial (Fin 2) ℚ
private abbrev VectorField := Derivation ℚ P P

private def dx : VectorField := pderiv 0
private def dy : VectorField := pderiv 1

private def coordinateValues : VectorField ≃ₗ[P] (Fin 2 → P) where
  toFun δ i := δ (X i)
  invFun := mkDerivation ℚ
  left_inv _ := derivation_ext (mkDerivation_X ℚ _)
  right_inv values := funext (mkDerivation_X ℚ values)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

example : coordinateValues dx = Pi.single 0 1 ∧ coordinateValues dy = Pi.single 1 1 := by
  constructor <;> funext i <;> exact pderiv_X _ i

private def coordForm (i : Fin 2) : OneCochain P VectorField where
  toFun δ := δ (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coordForm_apply (i : Fin 2) (δ : VectorField) : coordForm i δ = δ (X i) := rfl

private lemma commute_dx_dy : ⁅dx, dy⁆ = 0 := by
  apply Derivation.ext
  intro f
  change pderiv (R := ℚ) (0 : Fin 2) (pderiv 1 f) - pderiv 1 (pderiv 0 f) = 0
  exact sub_eq_zero.mpr (pderiv_comm 0 1 f)

example : d₀₁ ℚ (X 0 : P) dx = 1 := by simp [dx]

example : d₀₁ ℚ (L := VectorField) (X 0 : P) ≠ (X 0 : P) • d₀₁ ℚ (1 : P) := by
  rw [d₀₁_one, smul_zero]
  intro heq
  have h := DFunLike.congr_fun heq dx
  simp [dx] at h

private def weightedDY : OneCochain P VectorField := (X 0 : P) • coordForm 1

example : d₁₂ ℚ weightedDY ![dx, dy] = 1 := by
  rw [d₁₂_apply, commute_dx_dy]
  simp [weightedDY, dx, dy]

example : d₁₂ ℚ (d₀₁ ℚ (X 0 * X 1 : P)) ![dx, dy] = 0 := by
  rw [d₁₂_apply, commute_dx_dy]
  simp [dx, dy]

example : (d₁₂ ℚ).comp (d₀₁ ℚ (A := P) (L := VectorField)) = 0 := d₁₂_comp_d₀₁ ℚ

-- The bracket term cancels the derivative of the scalar coefficient in the second slot.
example : d₁₂ ℚ (coordForm 1) ![dx, (X 0 : P) • dy] = 0 := by
  have hbr := LieRinehartRing.leibniz_smul_right dx dy (X 0 : P)
  rw [d₁₂_apply, hbr, commute_dx_dy]
  simp [dx, dy]

private def swapVars : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private def swapCoeff : P ≃ₐ[ℚ] P := renameEquiv ℚ swapVars

@[simp] private lemma swapVars_zero : swapVars 0 = 1 := Equiv.swap_apply_left _ _
@[simp] private lemma swapVars_one : swapVars 1 = 0 := Equiv.swap_apply_right _ _

@[simp] private lemma swapCoeff_X (i : Fin 2) : swapCoeff (X i) = X (swapVars i) := by
  simp [swapCoeff, renameEquiv_apply]

@[simp] private lemma swapCoeff_symm_X_zero : swapCoeff.symm (X 0) = X 1 := by
  apply swapCoeff.injective
  simp

private def conjugate (e : P ≃ₐ[ℚ] P) (δ : VectorField) : VectorField :=
  δ.liftOfRightInverse e.apply_symm_apply (fun f h ↦ by
    have hf : f = 0 := e.injective (h.trans (map_zero e).symm)
    simp [hf])

@[simp] private lemma conjugate_apply (e : P ≃ₐ[ℚ] P) (δ : VectorField) (f : P) :
    conjugate e δ f = e (δ (e.symm f)) := rfl

private def swapCoordinates : LieRinehartAlgebra.Equiv swapCoeff VectorField VectorField where
  toLieEquiv :=
    { toFun := conjugate swapCoeff
      map_add' δ ε := by
        apply Derivation.ext
        intro f
        simp
      map_smul' r δ := by
        apply Derivation.ext
        intro f
        change swapCoeff.toLinearEquiv (r • δ (swapCoeff.symm f)) =
          r • swapCoeff.toLinearEquiv (δ (swapCoeff.symm f))
        exact swapCoeff.toLinearEquiv.map_smul r _
      map_lie' {δ ε} := by
        apply Derivation.ext
        intro f
        simp [Derivation.commutator_apply]
      invFun := conjugate swapCoeff.symm
      left_inv δ := by
        apply Derivation.ext
        intro f
        change conjugate swapCoeff.symm (conjugate swapCoeff δ) f = δ f
        simp
      right_inv δ := by
        apply Derivation.ext
        intro f
        change conjugate swapCoeff (conjugate swapCoeff.symm δ) f = δ f
        simp }
  map_coeff_smul' a δ := by
    apply Derivation.ext
    intro f
    change swapCoeff (a * δ (swapCoeff.symm f)) = swapCoeff a * swapCoeff (δ (swapCoeff.symm f))
    exact map_mul _ _ _
  map_anchor' δ a := by
    change swapCoeff (δ a) = swapCoeff (δ (swapCoeff.symm (swapCoeff a)))
    rw [AlgEquiv.symm_apply_apply]

private lemma swapCoordinates_pderiv (i : Fin 2) :
    swapCoordinates (pderiv i) = pderiv (swapVars i) := by
  apply Derivation.ext
  intro f
  change swapCoeff (pderiv i (swapCoeff.symm f)) = pderiv (swapVars i) f
  have h := pderiv_rename (R := ℚ) swapVars.injective i (swapCoeff.symm f)
  change pderiv (swapVars i) (swapCoeff (swapCoeff.symm f)) =
    swapCoeff (pderiv i (swapCoeff.symm f)) at h
  simpa only [AlgEquiv.apply_symm_apply] using h.symm

private lemma swapCoordinates_dx : swapCoordinates dx = dy := by
  simpa only [dx, dy, swapVars_zero] using swapCoordinates_pderiv 0

private lemma swapCoordinates_dy : swapCoordinates dy = dx := by
  simpa only [dx, dy, swapVars_one] using swapCoordinates_pderiv 1

private lemma swapCoordinates_inverse_dx : swapCoordinates.inverse dx = dy := by
  rw [← swapCoordinates_dy, LieRinehartAlgebra.Equiv.inverse_apply_apply]

private lemma swapCoordinates_inverse_dy : swapCoordinates.inverse dy = dx := by
  rw [← swapCoordinates_dx, LieRinehartAlgebra.Equiv.inverse_apply_apply]

example : swapCoordinates.oneCochainLinearEquiv weightedDY dx = X 1 := by
  rw [LieRinehartAlgebra.Equiv.oneCochainLinearEquiv_apply, swapCoordinates_inverse_dx]
  simp [weightedDY, dy]

example : swapCoordinates.oneCochainLinearEquiv weightedDY dy = 0 := by
  rw [LieRinehartAlgebra.Equiv.oneCochainLinearEquiv_apply, swapCoordinates_inverse_dy]
  simp [weightedDY, dx]

private def weightedArea : TwoCochain P VectorField :=
  wedge₁₁ ((X 0 : P) • coordForm 0) (coordForm 1)

example : swapCoordinates.twoCochainLinearEquiv weightedArea ![dx, dy] = -X 1 := by
  rw [LieRinehartAlgebra.Equiv.twoCochainLinearEquiv_apply, swapCoordinates_inverse_dx,
    swapCoordinates_inverse_dy]
  simp [weightedArea, dx, dy]

example : swapCoordinates.oneCochainLinearEquiv.symm weightedDY dx = X 1 := by
  rw [LieRinehartAlgebra.Equiv.oneCochainLinearEquiv_symm_apply, swapCoordinates_dx]
  simp [weightedDY, dy]

example : swapCoordinates.twoCochainLinearEquiv.symm weightedArea ![dx, dy] = -X 1 := by
  rw [LieRinehartAlgebra.Equiv.twoCochainLinearEquiv_symm_apply, swapCoordinates_dx,
    swapCoordinates_dy]
  simp [weightedArea, dx, dy]

example : swapCoordinates.oneCochainLinearEquiv.symm
    (swapCoordinates.oneCochainLinearEquiv weightedDY) = weightedDY :=
  swapCoordinates.oneCochainLinearEquiv.symm_apply_apply _

example : swapCoordinates.twoCochainLinearEquiv.symm
    (swapCoordinates.twoCochainLinearEquiv weightedArea) = weightedArea :=
  swapCoordinates.twoCochainLinearEquiv.symm_apply_apply _

example : d₀₁ ℚ (swapCoeff (X 0)) = swapCoordinates.oneCochainLinearEquiv (d₀₁ ℚ (X 0)) :=
  swapCoordinates.d₀₁_natural _

example : d₁₂ ℚ (swapCoordinates.oneCochainLinearEquiv weightedDY) ![dx, dy] = -1 := by
  rw [swapCoordinates.d₁₂_natural, LieRinehartAlgebra.Equiv.twoCochainLinearEquiv_apply,
    swapCoordinates_inverse_dx, swapCoordinates_inverse_dy, d₁₂_apply, ← lie_skew dy dx,
    commute_dx_dy]
  simp [weightedDY, dx, dy]

example : d₁₂ ℚ (swapCoordinates.oneCochainLinearEquiv.symm weightedDY) =
    swapCoordinates.twoCochainLinearEquiv.symm (d₁₂ ℚ weightedDY) :=
  swapCoordinates.d₁₂_natural_symm _

-- Multiplication is skew in characteristic two but has nonzero diagonal at one.
example : (∀ a b : ZMod 2, a * b = -(b * a)) ∧
    ¬∃ ω : TwoCochain (ZMod 2) (ZMod 2), ∀ a b, ω ![a, b] = a * b := by
  constructor
  · intro a b
    have h : -(1 : ZMod 2) = 1 := by decide
    rw [← neg_one_mul, h, one_mul, mul_comm]
  · rintro ⟨ω, hw⟩
    have h := hw 1 1
    simp at h
