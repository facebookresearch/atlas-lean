/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BergerPower
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A nonnormal square root of twice the identity -/

open Matrix Complex WithLp
open MathlibExt.Analysis.InnerProductSpace.NumericalRadius
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace BergerPowerTest

private abbrev A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 1, 0]
private noncomputable abbrev T := toEuclideanCLM (𝕜 := ℂ) A

private lemma form (x : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (T x) x = x 0 * conj (2 * x 1) + x 1 * conj (x 0) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM]
  simp [A, dotProduct, Fin.sum_univ_two, RCLike.star_def]

-- The elementary norm comparison gives only 1 as a lower bound. Applying the power
-- inequality to the explicit square gives √2, and an independent estimate bounds w(A) by 3/2.
example : Real.sqrt 2 ≤ numericalRadius T ∧ numericalRadius T ≤ 3 / 2 := by
  have sqA : A ^ 2 = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have lower := numericalRadius_matrix_pow_le A (k := 2) (by decide)
  rw [sqA, map_smul, map_one] at lower
  let x : EuclideanSpace ℂ (Fin 2) := toLp 2 (Pi.single 0 (1 : ℂ))
  have unit : ‖x‖ = 1 := by simp [x]
  have atx := le_numericalRadius (T := (2 : ℂ) • (1 : _ →L[ℂ] _)) unit
  have val : ‖inner ℂ (((2 : ℂ) • (1 : _ →L[ℂ] _)) x) x‖ = 2 := by
    change ‖inner ℂ ((2 : ℂ) • x) x‖ = 2
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]; norm_num [unit]
  rw [val] at atx
  refine ⟨(Real.sqrt_le_iff).2 ⟨numericalRadius_nonneg _, atx.trans lower⟩, ?_⟩
  apply numericalRadius_le (by norm_num); intro v hv
  rw [form]; apply (norm_add_le _ _).trans
  have n := v.norm_sq_eq; rw [hv, Fin.sum_univ_two] at n
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_ofNat]
  nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]

end BergerPowerTest
