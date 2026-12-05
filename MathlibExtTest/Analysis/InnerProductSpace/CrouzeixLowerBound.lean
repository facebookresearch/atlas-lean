/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.CrouzeixLowerBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.CrouzeixConstantWanted
open MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted
  (mem_numericalRange_iff numericalRange)
open scoped ENNReal Matrix

example : (2 : ℝ≥0∞) ≤ crouzeixConstant := Crouzeix2007LowerBound_holds

-- The radius bound for the witness is attained at a unit vector with equal real coordinates.
example : (1 / 2 : ℂ) ∈ matrixNumericalRange (!![0, 1; 0, 0] : ComplexSquareMatrix 2) := by
  let r : ℝ := Real.sqrt (1 / 2)
  have hr : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(r : ℂ), (r : ℂ)]
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 1; 0, 0]
  change (1 / 2 : ℂ) ∈ numericalRange T.adjoint
  refine (mem_numericalRange_iff _ _).2 ⟨x, ?_, ?_⟩
  · have hs := EuclideanSpace.norm_sq_eq x
    simp only [Fin.sum_univ_two] at hs
    change ‖x‖ ^ 2 = ‖(r : ℂ)‖ ^ 2 + ‖(r : ℂ)‖ ^ 2 at hs
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hr] at hs
    nlinarith [norm_nonneg x]
  · rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_two]
    have hTx : (T x).ofLp = ![(r : ℂ), 0] := by
      dsimp only [T]
      rw [Matrix.ofLp_toEuclideanCLM]
      ext i
      fin_cases i <;> simp [x, Matrix.mulVec, dotProduct]
    simp only [x, hTx, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      Complex.conj_ofReal, zero_mul, add_zero, ← sq, ← Complex.ofReal_pow, hr]
    norm_num
