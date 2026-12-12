/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.QuantumInformation.StateDependentNorm
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder ENNReal MatrixOrder NNReal

namespace StateDependentNormTest

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

-- The vector state at the first coordinate vector reads the top-left entry.
private def φ : Mat →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun M ↦ M 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun _ hM ↦ hM.posSemidef.diag_nonneg

private theorem φ_apply (M : Mat) : φ M = M 0 0 := rfl

private theorem φ_one : φ 1 = 1 := by simp [φ_apply]

private def p : Mat := !![1, 0; 0, 0]
private def n : Mat := !![0, 1; 0, 0]
private def b : Mat := !![0, 0; 2, 0]

private theorem quadratic (M : Mat) :
    φ (star M * M) = star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0 := by
  simp only [φ_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

private theorem b_sq : φ.stateSeminorm b ^ 2 = 4 := by
  rw [PositiveLinearMap.stateSeminorm_sq, quadratic]
  norm_num [b, Complex.mul_re, Complex.mul_im]

private theorem p_norm : φ.stateSeminorm p = 1 := by
  rw [PositiveLinearMap.stateSeminorm_apply, quadratic]
  simp [p]

-- The second row of the first column contributes to the seminorm; the second column does not.
example : φ.stateSeminorm b ^ 2 = 4 ∧ n ≠ 0 ∧ φ.stateSeminorm n = 0 := by
  refine ⟨b_sq, ?_, ?_⟩
  · intro h
    have he := congrArg (fun M : Mat ↦ M 0 1) h
    simp [n] at he
  · rw [PositiveLinearMap.stateSeminorm_apply, quadratic]
    simp [n]

-- This vector state is normalized; trace against the first-coordinate projection gives it too.
example : φ 1 = 1 ∧ ∀ M, φ M = star (Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ
    (M *ᵥ Pi.single 0 1) := by
  refine ⟨φ_one, fun M ↦ ?_⟩
  have hv : star (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [hv, Matrix.mulVec_single_one, single_dotProduct, one_mul, φ_apply]
  rfl

example (M : Mat) : (p * M).trace = φ M := by
  simp [p, φ_apply, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

-- The Cauchy–Schwarz pairing vanishes: the two output columns are perpendicular.
example : ‖φ (star p * b)‖ < φ.stateSeminorm p * φ.stateSeminorm b := by
  have h : φ (star p * b) = 0 := by
    simp [φ_apply, p, b, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  rw [h, norm_zero, p_norm, one_mul, PositiveLinearMap.stateSeminorm_apply, quadratic]
  apply Real.sqrt_pos.2
  norm_num [b, Complex.mul_re, Complex.mul_im]

-- Left multiplication by the one-entry partial isometry kills `p`.
example : star n * n ≤ 1 ∧ φ.stateSeminorm (n * p) < φ.stateSeminorm p := by
  constructor
  · have hp : 1 - star n * n = star p * p := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [n, p, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    exact sub_nonneg.mp (hp ▸ star_mul_self_nonneg p)
  · have hp : n * p = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [n, p, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hp, p_norm, map_zero]
    norm_num

example : φ.StateClose 0 n 0 ∧ ¬ φ.StateClose (-1) n n := by
  simp [PositiveLinearMap.stateClose_iff_sq, quadratic, n]

-- The endpoint distance from `b` to zero is exactly two.
example : φ.StateClose 2 b 0 ∧ ¬ φ.StateClose 1 b 0 := by
  rw [PositiveLinearMap.stateClose_iff_sq, PositiveLinearMap.stateClose_iff_sq, sub_zero]
  rw [← PositiveLinearMap.stateSeminorm_sq, b_sq]
  norm_num

-- A public client: concatenate two unit-error comparisons of concrete matrices.
example : φ.StateClose 2 (p + p) 0 := by
  have h₁ : φ.StateClose 1 (p + p) p := by
    simp [PositiveLinearMap.stateClose_iff_sq, quadratic, p]
  have h₂ : φ.StateClose 1 p 0 := by
    simp [PositiveLinearMap.stateClose_iff_sq, quadratic, p]
  simpa only [one_add_one_eq_two] using h₁.trans h₂

private def μ : PMF (Fin 2) :=
  PMF.ofFintype (fun q : Fin 2 ↦ if q = 0 then ↑(1 / 4 : ℝ≥0) else ↑(3 / 4 : ℝ≥0)) (by
    rw [Fin.sum_univ_two]
    change (↑(1 / 4 : ℝ≥0) + ↑(3 / 4 : ℝ≥0) : ℝ≥0∞) = 1
    rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
    apply NNReal.eq
    norm_num)

private def F (q o : Fin 2) : Mat := if q = 0 ∧ o = 0 then b else n

-- The expectation is (1/4) · (4 + 0) + (3/4) · (0 + 0) = 1, not an average over outcomes.
example : φ.StateFamilyClose μ 1 F 0 ∧ ¬ φ.StateFamilyClose μ (3 / 4) F 0 := by
  rw [PositiveLinearMap.stateFamilyClose_iff, PositiveLinearMap.stateFamilyClose_iff]
  simp only [μ, PMF.ofFintype_apply, Fin.sum_univ_two, F, Fin.isValue, Fin.reduceEq, and_true,
    and_false, ite_true, ite_false, Pi.zero_apply, sub_zero, quadratic, ENNReal.coe_toReal]
  norm_num [b, n, Complex.mul_re, Complex.mul_im]

example : φ.StateFamilyClose μ 0 (fun _ (_ : Fin 0) ↦ b) 0 := by
  simp [PositiveLinearMap.stateFamilyClose_iff]

-- A point mass at question 1 ignores the error at question 0.
example : φ.StateFamilyClose (PMF.pure 1) 0 F 0 := by
  rw [PositiveLinearMap.stateFamilyClose_iff]
  simp [Fin.sum_univ_two, F, n, quadratic, PMF.pure_apply]

-- For the scalar inclusion the pullback on 3 is the scalar identity, not a dimension factor.
example : φ.stateSeminorm (StarAlgHom.ofId ℂ Mat (3 : ℂ)) = 3 ∧
    (PositiveLinearMap.id ℂ ℂ).stateSeminorm (3 : ℂ) = 3 := by
  have h (z : ℂ) : φ (StarAlgHom.ofId ℂ Mat z) = z := by
    rw [StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul, φ_one, smul_eq_mul, mul_one]
  have h9 : Real.sqrt 9 = 3 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num) using 1
    norm_num
  rw [PositiveLinearMap.stateSeminorm_apply, PositiveLinearMap.stateSeminorm_apply,
    ← map_star (StarAlgHom.ofId ℂ Mat), ← map_mul (StarAlgHom.ofId ℂ Mat), h]
  norm_num [Complex.mul_re, Complex.mul_im, h9]

-- On the unit, the GNS representation acts as the identity at the unit vector.
open scoped Matrix.Norms.L2Operator in
example : ∃ ξ : φ.GNS, ‖ξ‖ = 1 ∧ φ.stateSeminorm 1 = ‖φ.gnsStarAlgHom 1 ξ‖ := by
  obtain ⟨ξ, hξ, -, -⟩ := φ.exists_gns_cyclic_vector φ_one
  refine ⟨ξ, hξ, ?_⟩
  rw [PositiveLinearMap.stateSeminorm_apply, star_one, one_mul, φ_one, map_one]
  simpa using hξ.symm

end StateDependentNormTest
