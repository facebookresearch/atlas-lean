/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SymplecticSpectrumPerturbation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Matrix Polynomial Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace MathlibExtTest.Analysis.Matrix.SymplecticSpectrumPerturbation

private abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin (n + n)) (Fin (n + n)) K
private noncomputable abbrev form (n : ℕ) :=
  reindex finSumFinEquiv finSumFinEquiv (Matrix.J (Fin n) ℝ)
private noncomputable abbrev model {n : ℕ} (A : Mat n ℝ) :=
  Complex.I • ((CFC.sqrt A * form n * CFC.sqrt A).map Complex.ofReal)

-- If the squared model is scalar, every symplectic eigenvalue equals the positive square root.
private lemma repeated {n : ℕ} {A : Mat n ℝ} (ha : A.PosDef) {v : ℝ} (hv : 0 < v)
    (hh : model A ^ 2 = algebraMap ℂ (Mat n ℂ) (v ^ 2 : ℂ)) (j : Fin n) :
    ha.symplecticEigenvalues j = v := by
  let d := ha.symplecticEigenvalues
  obtain ⟨_, hpos, hpoly⟩ := ha.symplecticEigenvalues_spec
  have hr : IsRoot (model A).charpoly (d j : ℂ) := by
    rw [hpoly, IsRoot, eval_prod]
    apply prod_eq_zero (mem_univ j); simp [d]
  have hs := spectrum.pow_mem_pow (model A) 2 ((model A).mem_spectrum_of_isRoot_charpoly hr)
  have : Nonempty (Fin (n + n)) := ⟨Fin.castAdd n j⟩
  rw [hh, spectrum.scalar_eq] at hs
  have he : d j ^ 2 = v ^ 2 := by exact_mod_cast (show (d j : ℂ) ^ 2 = (v : ℂ) ^ 2 from hs)
  exact (sq_eq_sq₀ (hpos j).le hv.le).mp he

-- Repeated values: all n symplectic eigenvalues of the identity are 1, not alternating ±1.
private lemma id_spectrum (n : ℕ) (j : Fin n) :
    (PosDef.one : (1 : Mat n ℝ).PosDef).symplecticEigenvalues j = 1 := by
  apply repeated PosDef.one zero_lt_one _ j
  have hc : (form n).map Complex.ofReal =
      reindex finSumFinEquiv finSumFinEquiv (Matrix.J (Fin n) ℂ) := by
    change reindex _ _ ((Matrix.J (Fin n) ℝ).map Complex.ofRealHom) = _; rw [map_J]
  let e := reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))
  have hs : (e (Matrix.J (Fin n) ℂ)) ^ 2 = -1 := by
    rw [sq, ← map_mul, J_squared, map_neg, map_one]
  simp only [model, CFC.sqrt_one, one_mul, mul_one, hc, smul_pow, Complex.I_sq, Complex.ofReal_one,
    one_pow, map_one]
  change (-1 : ℂ) • (e (Matrix.J (Fin n) ℂ)) ^ 2 = 1
  rw [hs]; simp

-- For the diagonal two-by-two matrix diag(9,4) the single symplectic eigenvalue is 6,
-- not either ordinary eigenvalue. Compare it with the identity through the perturbation theorem.
example : ∃ A : Mat 1 ℝ, ∃ ha : A.PosDef, ha.symplecticEigenvalues 0 = 6 ∧
    5 ≤ (Real.sqrt ‖A‖ + Real.sqrt ‖(1 : Mat 1 ℝ)‖) * Real.sqrt ‖A - 1‖ := by
  let A : Mat 1 ℝ := diagonal ![9,4]
  let S : Mat 1 ℝ := diagonal ![3,2]
  have ha : A.PosDef := PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hS : CFC.sqrt A = S := by
    apply CFC.sqrt_unique
    · rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i; fin_cases i <;> norm_num
    · exact (PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)).nonneg
  have hJ : form 1 = !![0,-1;1,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmodel : model A = !![0, -(6 * Complex.I); 6 * Complex.I, 0] := by
    simp only [model, hS, hJ]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S, Matrix.smul_apply, Matrix.map_apply, mul_diagonal, diagonal_mul, smul_eq_mul,
        mul_comm]
  have h6 : ha.symplecticEigenvalues 0 = 6 := by
    apply repeated ha (by norm_num) _ 0
    rw [hmodel, Algebra.algebraMap_eq_smul_one, sq]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, mul_assoc, show Complex.I * (6 * Complex.I) = -6 by
          calc Complex.I * (6 * Complex.I) = 6 * (Complex.I * Complex.I) := by ring
               _ = _ := by rw [Complex.I_mul_I]; norm_num]
  refine ⟨A, ha, h6, ?_⟩
  have h := (pi_norm_le_iff_of_nonneg (by positivity)).mp
    (ha.norm_symplecticEigenvalues_sub_le (PosDef.one : (1 : Mat 1 ℝ).PosDef)) (0 : Fin 1)
  simpa only [Pi.sub_apply, h6, id_spectrum, Real.norm_eq_abs, show |(6 : ℝ) - 1| = 5 by norm_num]
    using h

end MathlibExtTest.Analysis.Matrix.SymplecticSpectrumPerturbation
