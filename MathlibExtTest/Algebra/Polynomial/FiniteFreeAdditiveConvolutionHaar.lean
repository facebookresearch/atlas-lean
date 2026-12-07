/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolutionHaar
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Regression tests for the finite free additive convolution Haar identity
-/

open MeasureTheory Polynomial
open scoped Matrix

noncomputable section

local instance (d : ℕ) : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
local instance (d : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩

-- In dimension one the constant term is the negative of the two entries' sum.
private theorem coeff_zero_fin_one (A B : Matrix (Fin 1) (Fin 1) ℂ)
    (μ : Measure (Matrix.unitaryGroup (Fin 1) ℂ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    (finiteFreeAdditiveConvolution 1 A.charpoly B.charpoly).coeff 0 = -(A 0 0 + B 0 0) := by
  rw [finiteFreeAdditiveConvolution_charpoly_coeff_haar A B μ 0]
  have hcoeff (M : Matrix (Fin 1) (Fin 1) ℂ) : M.charpoly.coeff 0 = -M.trace := by
    simpa using (congrArg (fun z : ℂ ↦ -z) (Matrix.trace_eq_neg_charpoly_coeff M)).symm
  have htrace (U : Matrix.unitaryGroup (Fin 1) ℂ) :
      (U.val * B * U.valᴴ).trace = B.trace := by
    have hU : U.valᴴ * U.val = 1 := Matrix.UnitaryGroup.star_mul_self U
    rw [Matrix.trace_mul_comm (U.val * B), ← Matrix.mul_assoc, hU, one_mul]
  simp_rw [hcoeff, Matrix.trace_add, htrace, Matrix.trace_fin_one]
  simp [integral_const]

-- The empty matrix still has monic constant coefficient one.
private theorem coeff_zero_fin_zero (A B : Matrix (Fin 0) (Fin 0) ℂ)
    (μ : Measure (Matrix.unitaryGroup (Fin 0) ℂ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    (finiteFreeAdditiveConvolution 0 A.charpoly B.charpoly).coeff 0 = 1 := by
  rw [finiteFreeAdditiveConvolution_charpoly_coeff_haar A B μ 0]
  simp [integral_const]
