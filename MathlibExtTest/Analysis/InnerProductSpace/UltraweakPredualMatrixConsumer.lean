/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Analysis.VonNeumannAlgebra.Ultraweak
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ultraweak operator products and predual recovery on complex Euclidean space

On `ℂ²`, the rank-one matrix units `E₀₁` and `E₁₀` have different products
`E₀₀` and `E₁₁`. Their ultraweak copies retain those products and the
conjugate scalar involution. Canonical normal vector functionals distinguish
the diagonal products and compute the imaginary off-diagonal coefficients.

An explicit sum of two normal-predual evaluations reconstructs the operator
`E₀₁ + i E₁₀`; the conjugate predual equivalence reconstructs its adjoint.
The affine path from `E₀₁` to `i E₁₀` is ultraweak continuous, with explicit
normal evaluations and endpoint convergence. All norms and carriers are the
existing Euclidean, Hilbert-operator and normal-functional structures.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open VonNeumannAlgebra
open scoped CStarAlgebra InnerProductSpace Topology

namespace UltraweakPredualMatrixConsumer

private abbrev H := EuclideanSpace ℂ (Fin 2)
private abbrev Op := H →L[ℂ] H
private abbrev M : VonNeumannAlgebra H := ⊤
private abbrev UW := Ultraweak M
private abbrev NF := normalFunctionalSpace M

private def basis (i : Fin 2) : H := EuclideanSpace.single i 1
private def matrixUnit (i j : Fin 2) : Op := InnerProductSpace.rankOne ℂ (basis i) (basis j)

private theorem matrixUnit_apply (i j : Fin 2) (x : H) :
    matrixUnit i j x = x j • basis i := by
  simp only [matrixUnit, InnerProductSpace.rankOne_apply, basis,
    EuclideanSpace.inner_single_left, map_one, one_mul]

private theorem basis_inner (i j : Fin 2) :
    ⟪basis i, basis j⟫_ℂ = if i = j then 1 else 0 := by
  simp [basis, EuclideanSpace.inner_single_left, eq_comm]

private theorem matrixUnit_mul (i j k l : Fin 2) :
    matrixUnit i j * matrixUnit k l = (if j = k then (1 : ℂ) else 0) • matrixUnit i l := by
  simp only [matrixUnit, ContinuousLinearMap.mul_def,
    InnerProductSpace.rankOne_comp_rankOne, basis_inner]

private theorem matrixUnit_star (i j : Fin 2) : star (matrixUnit i j) = matrixUnit j i := by
  simp only [matrixUnit, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

private def algebraUnit (i j : Fin 2) : M := ⟨matrixUnit i j, by
  change matrixUnit i j ∈ (⊤ : StarSubalgebra ℂ Op)
  simp⟩

private theorem algebraUnit_mul (i j k l : Fin 2) :
    algebraUnit i j * algebraUnit k l =
      (if j = k then (1 : ℂ) else 0) • algebraUnit i l := by
  apply Subtype.ext
  exact matrixUnit_mul i j k l

private theorem algebraUnit_star (i j : Fin 2) : star (algebraUnit i j) = algebraUnit j i := by
  apply Subtype.ext
  exact matrixUnit_star i j

private def weakUnit (i j : Fin 2) : UW := (ultraweakLinearEquiv M).symm (algebraUnit i j)
private def mixed : H := basis 0 + Complex.I • basis 1

private def ev (ξ η : H) (x : UW) : ℂ :=
  normalFunctionalPairing M (ultraweakLinearEquiv M x) (normalVectorFunctional M ξ η)

private theorem ev_eq (ξ η : H) (x : UW) :
    ev ξ η x = ⟪ξ, ((ultraweakLinearEquiv M x : M) : Op) η⟫_ℂ := by
  rw [ev, normalFunctionalPairing_apply]
  change vectorFunctional M ξ η (ultraweakLinearEquiv M x) = _
  exact vectorFunctional_apply M ξ η _

private theorem ev_continuous (ξ η : H) : Continuous (ev ξ η) := by
  have he : ev ξ η = fun x : UW =>
      (normalVectorFunctional M ξ η : StrongDual ℂ M) (ultraweakLinearEquiv M x) := by
    funext x
    change normalFunctionalPairing M (ultraweakLinearEquiv M x)
      (normalVectorFunctional M ξ η) = _
    exact normalFunctionalPairing_apply M (ultraweakLinearEquiv M x)
      (normalVectorFunctional M ξ η)
  rw [he]
  exact ultraweak_eval_continuous M (normalVectorFunctional M ξ η)

private abbrev J := normalFunctionalEvaluationEquiv M

private def predualFunctional : StrongDual ℂ NF :=
  normalFunctionalEvaluation M (algebraUnit 0 1) +
    Complex.I • normalFunctionalEvaluation M (algebraUnit 1 0)

private def recovered : M := J.symm predualFunctional

private theorem recovered_eq : recovered = algebraUnit 0 1 + Complex.I • algebraUnit 1 0 := by
  apply J.injective
  change J (J.symm predualFunctional) = J (algebraUnit 0 1 + Complex.I • algebraUnit 1 0)
  rw [J.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro φ
  simp only [predualFunctional, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, normalFunctionalEvaluation_apply,
    normalFunctionalEvaluationEquiv_apply, map_add, map_smul]

private def conjugateRecovered : M := normalFunctionalPredualConjugateEquiv M predualFunctional

private theorem conjugateRecovered_eq : conjugateRecovered = star recovered := rfl

private def normPath : C(unitInterval, M) where
  toFun t := ((1 : ℂ) - ((t : ℝ) : ℂ)) • algebraUnit 0 1 +
    ((t : ℝ) : ℂ) • (Complex.I • algebraUnit 1 0)
  continuous_toFun := by
    have ht : Continuous (fun t : unitInterval => ((t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_subtype_val
    exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const)

private def weakPath : C(unitInterval, UW) :=
  ⟨fun t => (ultraweakLinearEquiv M).symm (normPath t),
    (continuous_toUltraweak M).comp normPath.continuous⟩

private theorem weakPath_zero : weakPath 0 = weakUnit 0 1 := by
  apply (ultraweakLinearEquiv M).injective
  change ((1 : ℂ) - (((0 : unitInterval) : ℝ) : ℂ)) • algebraUnit 0 1 +
    (((0 : unitInterval) : ℝ) : ℂ) • (Complex.I • algebraUnit 1 0) = algebraUnit 0 1
  simp

private theorem weakPath_one : weakPath 1 = Complex.I • weakUnit 1 0 := by
  apply (ultraweakLinearEquiv M).injective
  change ((1 : ℂ) - (((1 : unitInterval) : ℝ) : ℂ)) • algebraUnit 0 1 +
    (((1 : unitInterval) : ℝ) : ℂ) • (Complex.I • algebraUnit 1 0) =
      Complex.I • algebraUnit 1 0
  simp

-- 1. The first off-diagonal operator acts on the two canonical vectors.
example : matrixUnit 0 1 (basis 1) = basis 0 ∧ matrixUnit 0 1 (basis 0) = 0 := by
  constructor <;> simp [matrixUnit_apply, basis]

-- 2. The opposite matrix unit has the opposite actual action.
example : matrixUnit 1 0 (basis 0) = basis 1 ∧ matrixUnit 1 0 (basis 1) = 0 := by
  constructor <;> simp [matrixUnit_apply, basis]

-- 3. Both ultraweak products recover their genuine, different diagonal operators.
example : ultraweakStarAlgEquiv M (weakUnit 0 1 * weakUnit 1 0) = algebraUnit 0 0 ∧
    ultraweakStarAlgEquiv M (weakUnit 1 0 * weakUnit 0 1) = algebraUnit 1 1 := by
  change algebraUnit 0 1 * algebraUnit 1 0 = algebraUnit 0 0 ∧
    algebraUnit 1 0 * algebraUnit 0 1 = algebraUnit 1 1
  constructor <;> simp [algebraUnit_mul]

-- 4. The ultraweak algebra retains this concrete failure of commutativity.
example : weakUnit 0 1 * weakUnit 1 0 ≠ weakUnit 1 0 * weakUnit 0 1 := by
  intro h
  have hx := congrArg (fun x : UW => (((ultraweakLinearEquiv M x : M) : Op) (basis 0)) 0) h
  change (matrixUnit 0 1 (matrixUnit 1 0 (basis 0))) 0 =
    (matrixUnit 1 0 (matrixUnit 0 1 (basis 0))) 0 at hx
  simp [matrixUnit_apply, basis] at hx

-- 5. A nonreal scalar is conjugated when taking the actual operator adjoint.
example : star (((1 : ℂ) + 2 * Complex.I) • weakUnit 0 1) =
    ((1 : ℂ) - 2 * Complex.I) • weakUnit 1 0 := by
  apply (ultraweakStarAlgEquiv M).injective
  change star (((1 : ℂ) + 2 * Complex.I) • algebraUnit 0 1) =
    ((1 : ℂ) - 2 * Complex.I) • algebraUnit 1 0
  rw [star_smul, algebraUnit_star]
  simp [sub_eq_add_neg]

-- 6. The first normal vector evaluation distinguishes the two product orders.
example : ev (basis 0) (basis 0) (weakUnit 0 1 * weakUnit 1 0) = 1 ∧
    ev (basis 0) (basis 0) (weakUnit 1 0 * weakUnit 0 1) = 0 := by
  simp only [ev_eq]
  change ⟪basis 0, matrixUnit 0 1 (matrixUnit 1 0 (basis 0))⟫_ℂ = 1 ∧
    ⟪basis 0, matrixUnit 1 0 (matrixUnit 0 1 (basis 0))⟫_ℂ = 0
  constructor <;> simp [matrixUnit_apply, basis, EuclideanSpace.inner_single_left]

-- 7. The second normal vector evaluation distinguishes them in reverse.
example : ev (basis 1) (basis 1) (weakUnit 0 1 * weakUnit 1 0) = 0 ∧
    ev (basis 1) (basis 1) (weakUnit 1 0 * weakUnit 0 1) = 1 := by
  simp only [ev_eq]
  change ⟪basis 1, matrixUnit 0 1 (matrixUnit 1 0 (basis 1))⟫_ℂ = 0 ∧
    ⟪basis 1, matrixUnit 1 0 (matrixUnit 0 1 (basis 1))⟫_ℂ = 1
  constructor <;> simp [matrixUnit_apply, basis, EuclideanSpace.inner_single_left]

-- 8. A mixed complex vector sees conjugate imaginary matrix coefficients.
example : ev mixed mixed (weakUnit 0 1) = Complex.I ∧
    ev mixed mixed (weakUnit 1 0) = -Complex.I := by
  simp only [ev_eq]
  change ⟪mixed, matrixUnit 0 1 mixed⟫_ℂ = Complex.I ∧
    ⟪mixed, matrixUnit 1 0 mixed⟫_ℂ = -Complex.I
  constructor <;> simp [matrixUnit_apply, mixed, basis, inner_add_left,
    inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]

-- 9. The first vector slot is conjugate-linear, with a concrete nonzero value.
example : ev (Complex.I • basis 0) (basis 1) (weakUnit 0 1) = -Complex.I := by
  rw [ev_eq]
  change ⟪Complex.I • basis 0, matrixUnit 0 1 (basis 1)⟫_ℂ = -Complex.I
  simp [matrixUnit_apply, basis, inner_smul_left, EuclideanSpace.inner_single_left]

-- 10. The actual predual dual functional reconstructs a full off-diagonal operator.
example : predualFunctional (normalVectorFunctional M (basis 0) (basis 1)) = 1 ∧
    predualFunctional (normalVectorFunctional M (basis 1) (basis 0)) = Complex.I ∧
      ((recovered : M) : Op) (basis 0) = Complex.I • basis 1 ∧
        ((recovered : M) : Op) (basis 1) = basis 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [predualFunctional, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, normalFunctionalEvaluation_apply,
      normalVectorFunctional, vectorFunctional_apply]
    change ⟪basis 0, matrixUnit 0 1 (basis 1)⟫_ℂ +
      Complex.I * ⟪basis 0, matrixUnit 1 0 (basis 1)⟫_ℂ = 1
    simp [matrixUnit_apply, basis, EuclideanSpace.inner_single_left]
  · simp only [predualFunctional, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, normalFunctionalEvaluation_apply,
      normalVectorFunctional, vectorFunctional_apply]
    change ⟪basis 1, matrixUnit 0 1 (basis 0)⟫_ℂ +
      Complex.I * ⟪basis 1, matrixUnit 1 0 (basis 0)⟫_ℂ = Complex.I
    simp [matrixUnit_apply, basis, EuclideanSpace.inner_single_left]
  · rw [recovered_eq]
    change (matrixUnit 0 1 + Complex.I • matrixUnit 1 0) (basis 0) = Complex.I • basis 1
    simp [matrixUnit_apply, basis]
  · rw [recovered_eq]
    change (matrixUnit 0 1 + Complex.I • matrixUnit 1 0) (basis 1) = basis 0
    simp [matrixUnit_apply, basis]

-- 11. Conjugate predual recovery produces its adjoint, with the conjugated phase.
example : ((conjugateRecovered : M) : Op) (basis 0) = basis 1 ∧
    ((conjugateRecovered : M) : Op) (basis 1) = -Complex.I • basis 0 := by
  simp only [conjugateRecovered_eq, recovered_eq, star_add, star_smul, algebraUnit_star]
  change (matrixUnit 1 0 + star Complex.I • matrixUnit 0 1) (basis 0) = basis 1 ∧
    (matrixUnit 1 0 + star Complex.I • matrixUnit 0 1) (basis 1) = -Complex.I • basis 0
  constructor <;> simp [matrixUnit_apply, basis]

-- 12. The constructed ultraweak path has continuous, explicitly computed evaluations.
example : Continuous (fun t : unitInterval => ev (basis 0) (basis 1) (weakPath t)) ∧
    ∀ t : unitInterval,
      ev (basis 0) (basis 1) (weakPath t) = 1 - ((t : ℝ) : ℂ) ∧
        ev (basis 1) (basis 0) (weakPath t) = ((t : ℝ) : ℂ) * Complex.I := by
  refine ⟨(ev_continuous _ _).comp weakPath.continuous, ?_⟩
  intro t
  simp only [ev_eq]
  change ⟪basis 0, (((1 : ℂ) - ((t : ℝ) : ℂ)) • matrixUnit 0 1 +
    ((t : ℝ) : ℂ) • (Complex.I • matrixUnit 1 0)) (basis 1)⟫_ℂ = _ ∧
    ⟪basis 1, (((1 : ℂ) - ((t : ℝ) : ℂ)) • matrixUnit 0 1 +
      ((t : ℝ) : ℂ) • (Complex.I • matrixUnit 1 0)) (basis 0)⟫_ℂ = _
  constructor <;> simp [matrixUnit_apply, basis, EuclideanSpace.inner_single_left,
    inner_smul_right, smul_smul]

-- 13. All normal evaluations yield genuine ultraweak convergence to the specified endpoint.
example : weakPath 0 = weakUnit 0 1 ∧
    Filter.Tendsto (fun t : unitInterval => weakPath t) (𝓝 1) (𝓝 (Complex.I • weakUnit 1 0)) := by
  refine ⟨weakPath_zero, ?_⟩
  apply (ultraweak_tendsto_iff M).2
  intro φ
  have h := ((ultraweak_eval_continuous M φ).comp weakPath.continuous).tendsto (1 : unitInterval)
  simp only [Function.comp_apply] at h
  rw [weakPath_one] at h
  exact h

end UltraweakPredualMatrixConsumer
