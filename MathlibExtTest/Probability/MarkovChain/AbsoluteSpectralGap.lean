/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap

/-! Weighted Rayleigh quotients on two-state chains. -/

open Matrix MathlibExt.Probability.AbsoluteSpectralGap

private noncomputable def uniformWeight : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private def signVector : Fin 2 → ℝ := ![1, -1]
private def alternatingKernel : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem alternatingKernel_apply_sign : alternatingKernel *ᵥ signVector = -signVector := by
  funext i
  fin_cases i <;>
    norm_num [alternatingKernel, signVector, mulVec, dotProduct, Fin.sum_univ_two]

/-- The opposite signs have zero mean but unit weighted squared norm. -/
example : (∑ x, uniformWeight x * signVector x = 0) ∧
    weightedPairing uniformWeight signVector signVector = 1 := by
  rw [weightedPairing_eq_sum]
  norm_num [uniformWeight, signVector, Fin.sum_univ_two]

/-- On the alternating chain, the signed Rayleigh numerator is negative. -/
example : weightedPairing uniformWeight signVector (alternatingKernel *ᵥ signVector) = -1 := by
  rw [alternatingKernel_apply_sign, weightedPairing_eq_sum]
  norm_num [uniformWeight, signVector, Fin.sum_univ_two]

/-- Taking the modulus gives absolute Rayleigh quotient one on the alternating chain. -/
example : absRayleigh uniformWeight alternatingKernel signVector = 1 := by
  rw [absRayleigh_eq, alternatingKernel_apply_sign, weightedPairing_eq_sum, weightedPairing_eq_sum]
  norm_num [uniformWeight, signVector, Fin.sum_univ_two]

/-- The identity transition also has absolute Rayleigh quotient one on this nonzero vector. -/
example : absRayleigh uniformWeight (1 : Matrix (Fin 2) (Fin 2) ℝ) signVector = 1 := by
  rw [absRayleigh_eq, one_mulVec, weightedPairing_eq_sum]
  norm_num [uniformWeight, signVector, Fin.sum_univ_two]
