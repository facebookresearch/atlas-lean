/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Econometrics.ApproximateFactorModel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Tests for the approximate factor model and its principal components estimator

* The model is the source's: the data matrix is the common component plus the errors, and a
  one-factor model with loading `a` and factor `b` has data `a * b + e`.
* The estimated loadings and common components are what the source's formulas say: with one
  factor and `T = 1`, `Λ̃ᵀ = F̃ᵀ X / T` and `C̃ = F̃ Λ̃ᵀ` compute to their closed forms.
* `eigenvalueMatrix` is diagonal, carries the `r` largest eigenvalues scaled by `(N T)⁻¹`, and
  is not the identity, so the scaling is not dropped.
* A path of sizes is one whose minimum grows: `n ↦ (n, n)` is one, and `n ↦ (n, 3)` is not, so
  the condition is not vacuous.
* `BaiAssumptions` is pinned where its earlier form was vacuous: its Assumption G rejects a
  pair of positive definite matrices whose product has a repeated eigenvalue even though that
  product is not symmetric, and its Assumption F bounds the Frobenius norm of an `r × r`
  matrix, not of a vector.
-/

namespace Domains.Economics.FactorModel

open Matrix Filter MeasureTheory ProbabilityTheory

set_option autoImplicit false

/-! ### The model -/

/-- The common component of a one-factor model is the product of the loading and the factor. -/
example (a b : ℝ) :
    commonComponent (r := 1) (N := 1) (T := 1) (fun _ => WithLp.toLp 2 fun _ => a)
      (fun _ => WithLp.toLp 2 fun _ => b) 0 0 = a * b := by
  simp [commonComponent, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The data of a one-factor model is the common component plus the error. -/
example (a b c : ℝ) :
    observed (r := 1) (N := 1) (T := 1) (fun _ => WithLp.toLp 2 fun _ => a)
      (fun _ => WithLp.toLp 2 fun _ => b) (fun _ _ => c) 0 0 = a * b + c := by
  simp [observed, commonComponent, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The matrix form `X = F⁰ Λ⁰ᵀ + e` holds, for every model. -/
example {r N T : ℕ} (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (e : Fin N → Fin T → ℝ) :
    dataMatrix lam F e = factorMatrix F * (loadingMatrix lam)ᵀ + Matrix.of fun t i => e i t :=
  dataMatrix_eq lam F e

/-- With no errors the data is exactly the common component. -/
example {r N T : ℕ} (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (i : Fin N) (t : Fin T) :
    observed lam F (fun _ _ => 0) i t = commonComponent lam F i t := by
  simp [observed]

/-! ### The estimator -/

/-- The estimated factors are normalized: `F̃ᵀ F̃ = T • 1`. -/
example {T N r : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) :
    (pcFactors X hrT)ᵀ * pcFactors X hrT = (T : ℝ) • 1 :=
  pcFactors_transpose_mul_self X hrT

/-- Their columns are eigenvectors of `X Xᵀ` for the eigenvalues `V_NT` carries. -/
example {T N r : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T)
    (hNT : (N : ℝ) * (T : ℝ) ≠ 0) :
    X * Xᵀ * pcFactors X hrT =
      pcFactors X hrT * (((N : ℝ) * (T : ℝ)) • eigenvalueMatrix N X hrT) :=
  mul_pcFactors X hrT hNT

/-- The estimated loadings satisfy `Λ̃ᵀ = F̃ᵀ X / T`. -/
example {T N r : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) :
    (pcLoadings X hrT)ᵀ = (T : ℝ)⁻¹ • ((pcFactors X hrT)ᵀ * X) := by
  simp [pcLoadings]

/-- The estimated common components are `C̃ = F̃ Λ̃ᵀ`. -/
example {T N r : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) (t : Fin T) (i : Fin N) :
    pcCommon X hrT t i = ∑ k, pcFactors X hrT t k * pcLoadings X hrT i k := by
  simp [pcCommon, Matrix.mul_apply]

/-- `V_NT` is diagonal: its off-diagonal entries vanish. -/
example {T N r : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) (j k : Fin r) (hjk : j ≠ k) :
    eigenvalueMatrix N X hrT j k = 0 := by
  simp [eigenvalueMatrix, Matrix.diagonal_apply_ne _ hjk]

/-- Its diagonal entries are the eigenvalues of `X Xᵀ` scaled by `(N T)⁻¹`, so the scaling is
part of the definition. -/
example {T N r : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) (j : Fin r) :
    eigenvalueMatrix N X hrT j j = ((N : ℝ) * (T : ℝ))⁻¹ *
      LinearMap.IsSymmetric.eigenvalues
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_mul_transpose_self X))
        finrank_euclideanSpace_fin (Fin.castLE hrT j) := by
  simp [eigenvalueMatrix]

/-! ### Paths of sample sizes -/

/-- The diagonal path `n ↦ (n, n)` is a path of sample sizes. -/
example : IsSizePath (fun n => n) (fun n => n) where
  tendsto_min := by
    simp only [min_self]
    exact Filter.tendsto_id

/-- A path whose second size is bounded is not one, so the condition has content. -/
example : ¬ IsSizePath (fun n => n) (fun _ => 3) := by
  intro h
  have := h.tendsto_min.eventually_ge_atTop 4
  obtain ⟨n, hn⟩ := this.exists
  omega

/-! ### The assumptions are not vacuous -/

section Vacuity

open Polynomial

/-- Two positive definite matrices whose product is not symmetric. -/
private def sigFEx : Matrix (Fin 3) (Fin 3) ℝ := !![5, 0, 3; 0, 1, 0; 3, 0, 2]

/-- The second of them. -/
private def sigLamEx : Matrix (Fin 3) (Fin 3) ℝ := !![3, 0, -5; 0, 1, 0; -5, 0, 9]

private def amEx : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 1, 0; 1, 0, 1]

private def aiEx : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -1; 0, 1, 0; -1, 0, 2]

private theorem aiEx_amEx : aiEx * amEx = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aiEx, amEx, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private theorem amEx_aiEx : amEx * aiEx = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aiEx, amEx, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- `Σ_F` of the example is positive definite. -/
theorem sigFEx_posDef : sigFEx.PosDef := by
  have h : sigFEx = amExᴴ * 1 * amEx := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigFEx, amEx, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [h]
  refine Matrix.PosDef.one.conjTranspose_mul_mul_same ?_
  exact Function.LeftInverse.injective (g := aiEx.mulVec) fun x => by
    rw [Matrix.mulVec_mulVec, aiEx_amEx, Matrix.one_mulVec]

/-- `Σ_Λ` of the example is positive definite. -/
theorem sigLamEx_posDef : sigLamEx.PosDef := by
  have h : sigLamEx = aiExᴴ * Matrix.diagonal ![1, 1, 2] * aiEx := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigLamEx, aiEx, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [h]
  refine Matrix.PosDef.conjTranspose_mul_mul_same ?_ ?_
  · rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  · exact Function.LeftInverse.injective (g := amEx.mulVec) fun x => by
      rw [Matrix.mulVec_mulVec, amEx_aiEx, Matrix.one_mulVec]

private theorem prodEx : sigLamEx * sigFEx = !![0, 0, -1; 0, 1, 0; 2, 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigLamEx, sigFEx, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Their product is not symmetric, so an Assumption G phrased through a symmetric-matrix
eigenvalue list would say nothing about this pair. -/
theorem prodEx_not_isHermitian : ¬ (sigLamEx * sigFEx).IsHermitian := by
  rw [prodEx]
  intro h
  have := congrFun (congrFun h 0) 2
  simp [Matrix.conjTranspose_apply] at this
  norm_num at this

private theorem charpolyEx :
    (sigLamEx * sigFEx).charpoly = (X - 1) ^ 2 * (X - 2) := by
  rw [prodEx]
  simp only [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply]
  simp
  rw [show (C (3 : ℝ)) = 3 from map_ofNat C 3, show (C (2 : ℝ)) = 2 from map_ofNat C 2]
  ring

/-- **Assumption G has content.** Its eigenvalues are `1, 1, 2`, so the characteristic
polynomial is not separable and the assumption rejects the pair. -/
theorem not_separable_charpolyEx : ¬ (sigLamEx * sigFEx).charpoly.Separable := by
  rw [charpolyEx]
  intro h
  have : IsUnit (X - C (1 : ℝ)) := h.squarefree (X - C 1) ⟨X - 2, by rw [C_1]; ring⟩
  exact Polynomial.not_isUnit_X_sub_C _ this

/-- So no assumption bundle over this pair exists, whatever its data. -/
theorem not_baiAssumptions_of_sigEx {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (bigN bigT : ℕ → ℕ)
    (F : (n : ℕ) → Ω → Fin (bigT n) → EuclideanSpace ℝ (Fin 3))
    (lam : (n : ℕ) → Fin (bigN n) → EuclideanSpace ℝ (Fin 3))
    (e : (n : ℕ) → Ω → Fin (bigN n) → Fin (bigT n) → ℝ) (M lamBar : ℝ)
    (gamma : (n : ℕ) → Fin (bigT n) → Fin (bigT n) → ℝ)
    (tau : (n : ℕ) → Fin (bigN n) → Fin (bigN n) → ℝ)
    (tauJoint : (n : ℕ) → Fin (bigN n) → Fin (bigN n) → Fin (bigT n) → Fin (bigT n) → ℝ)
    (capGamma capPhi : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (Zcross Ztime : ℕ → Ω' → EuclideanSpace ℝ (Fin 3)) :
    ¬ BaiAssumptions P 3 bigN bigT F lam e M lamBar sigFEx sigLamEx gamma tau tauJoint P'
      capGamma capPhi Zcross Ztime :=
  fun h => not_separable_charpolyEx h.G_distinct

/-- **Assumption F's second bound is on the right quantity.** At `r = 1` the summand
`e_kt • F_t λ_kᵀ` is linear in the factor, `F_t λ_k e_kt`, not the quadratic
`⟪λ_k, F_t⟫ e_kt F_t` that a vector-valued reading would give. The two differ, for instance at
`F_t = λ_k = e_kt = 2`. -/
theorem vecMulVec_ne_quadratic :
    (2 : ℝ) • Matrix.vecMulVec (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) 0 0 ≠
      inner ℝ (WithLp.toLp 2 fun _ : Fin 1 => (2 : ℝ))
        (WithLp.toLp 2 fun _ : Fin 1 => (2 : ℝ)) * 2 * 2 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq]
  simp [Matrix.vecMulVec_apply]
  norm_num

end Vacuity

/-! ### Axiom audit -/

#print axioms commonComponent
#print axioms observed
#print axioms dataMatrix
#print axioms dataMatrix_eq
#print axioms pcFactors
#print axioms pcLoadings
#print axioms pcCommon
#print axioms eigenvalueMatrix
#print axioms pcFactors_transpose_mul_self
#print axioms mul_pcFactors
#print axioms isHermitian_mul_transpose_self
#print axioms sigFEx_posDef
#print axioms sigLamEx_posDef
#print axioms prodEx_not_isHermitian
#print axioms not_separable_charpolyEx
#print axioms not_baiAssumptions_of_sigEx
#print axioms vecMulVec_ne_quadratic
#print axioms IsSizePath
#print axioms BaiAssumptions

end Domains.Economics.FactorModel
