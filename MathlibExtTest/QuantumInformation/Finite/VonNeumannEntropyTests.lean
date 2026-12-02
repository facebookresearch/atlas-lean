/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.VonNeumannEntropy
import MathlibExt.QuantumInformation.Finite.MaximallyMixed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete clients of the finite-dimensional von Neumann entropy API. -/

open Matrix QuantumInformation.Finite
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 200000

namespace VonNeumannEntropyTests

private theorem maximallyMixedBool_entropy :
    vonNeumannEntropy (DensityMatrix.maximallyMixed Bool).mat = Real.log 2 := by
  let M := Matrix Bool Bool ℂ
  change (cfc Real.negMulLog ((DensityMatrix.maximallyMixed Bool : DensityMatrix Bool) : M)).trace.re = _
  rw [DensityMatrix.coe_maximallyMixed, Fintype.card_bool, Nat.cast_ofNat,
    ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_bool,
    Nat.cast_ofNat, Complex.smul_re]
  change Real.negMulLog (2⁻¹ : ℝ) * 2 = Real.log 2
  simp only [Real.negMulLog_def, Real.log_inv]
  ring

private theorem maximallyMixedBool_spectral_nats :
    (∑ i, Real.negMulLog
      ((DensityMatrix.maximallyMixed Bool).posSemidef.isHermitian.eigenvalues i)) = Real.log 2 := by
  rw [← vonNeumannEntropy_eq_sum
    (DensityMatrix.maximallyMixed Bool).posSemidef.isHermitian, maximallyMixedBool_entropy]

private theorem maximallyMixedBool_spectral_bits :
    (∑ i, Real.negMulLog
      ((DensityMatrix.maximallyMixed Bool).posSemidef.isHermitian.eigenvalues i)) /
      Real.log 2 = 1 := by
  rw [← vonNeumannEntropy_div_log_two_eq_sum
    (DensityMatrix.maximallyMixed Bool).posSemidef.isHermitian, maximallyMixedBool_entropy]
  exact div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))

private theorem singleton_upper :
    vonNeumannEntropy (DensityMatrix.maximallyMixed (Fin 1)).mat ≤ 0 := by
  simpa using vonNeumannEntropy_le_log_card (DensityMatrix.maximallyMixed (Fin 1))

private theorem maximallyMixedBool_deficit :
    Real.log 2 - vonNeumannEntropy (DensityMatrix.maximallyMixed Bool).mat ≤
      2 * (((DensityMatrix.maximallyMixed Bool).mat *
        (DensityMatrix.maximallyMixed Bool).mat).trace.re) - 1 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    log_card_sub_vonNeumannEntropy_le (DensityMatrix.maximallyMixed Bool)

private theorem scalar_path_continuous :
    Continuous (fun x : ℝ ↦ vonNeumannEntropy (Matrix.diagonal (fun _ : Unit ↦ (x : ℂ)))) := by
  apply continuous_vonNeumannEntropy
  · fun_prop
  · intro x
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [isSelfAdjoint_iff]

-- Trace normalization matters: the zero positive semidefinite matrix violates the deficit bound.
private theorem zero_matrix_violates_deficit :
    ¬ (Real.log 2 - vonNeumannEntropy (0 : Matrix Bool Bool ℂ) ≤
      2 * (((0 : Matrix Bool Bool ℂ) * 0).trace.re) - 1) := by
  have hzero : vonNeumannEntropy (0 : Matrix Bool Bool ℂ) = 0 := by
    change (cfc Real.negMulLog (0 : Matrix Bool Bool ℂ)).trace.re = 0
    simp
  simp only [hzero, sub_zero, zero_mul, Matrix.trace_zero, Complex.zero_re]
  exact not_le_of_gt (lt_of_lt_of_le (by norm_num) (Real.log_nonneg (by norm_num)))

end VonNeumannEntropyTests
