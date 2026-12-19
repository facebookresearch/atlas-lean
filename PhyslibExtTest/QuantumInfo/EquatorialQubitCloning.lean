/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.EquatorialQubitCloning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open EquatorialCloning Matrix HermitianMat Complex Real
open scoped Matrix ComplexOrder MState

namespace EquatorialQubitCloningExamples

private abbrev Q := Fin 2
private abbrev K := Q × Q
private def W : Matrix K Q ℂ := fun a i ↦ if a = (i,0) then 1 else 0

-- A legitimate asymmetric competitor keeps the input in its first output and prepares |0⟩
-- in the second. The eight-term bound must not assume the two marginals are equal.
private def keepFirst : CPTPMap Q K where
  toLinearMap := MatrixMap.conj W
  cp := MatrixMap.conj_isCompletelyPositive _
  TP := by
    have hw : Wᴴ * W = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [W, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type, Matrix.one_apply]
    intro X; change (W * X * Wᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hw, one_mul]

private lemma keepFirst_out (σ : MState Q) : keepFirst σ = σ.prod (MState.pure (Ket.basis 0)) := by
  apply MState.ext_m; ext ⟨i,a⟩ ⟨j,b⟩
  change (W * σ.m * Wᴴ) (i,a) (j,b) = σ.m i j * (MState.pure (Ket.basis 0 : Ket Q)).m a b
  fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, Ket.basis,
    Ket.apply, Prod.mk.injEq]

example (z : ℂ) (hz : Complex.normSq z = 1) : marginalFidelities keepFirst z hz = (1, 1/2) := by
  unfold marginalFidelities; simp only [keepFirst_out, MState.traceRight_prod_eq,
    MState.traceLeft_prod_eq]
  apply Prod.ext
  · let ψ := equatorialKet z hz
    have h : ((inner Prob (MState.pure ψ) (MState.pure ψ) : Prob) : ℝ) = 1 := by
      rw [MState.pure_inner]; simp [Braket.dot_self_eq_one]
    exact h
  · rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
    change (((MState.pure (Ket.basis 0 : Ket Q)).m * (MState.pure (equatorialKet z hz)).m).trace).re
      = 1/2
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, MState.pure_apply, Ket.basis,
      Ket.apply, equatorialKet, Complex.mul_re,
      Complex.mul_im, map_ofNat]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

-- A +Y input produces a negative imaginary upper off-diagonal, rather than its conjugate.
example : let σ := MState.pure (equatorialKet I (by norm_num))
    (cloner σ).traceRight.m 0 1 = -I * ((Real.sqrt 2 : ℝ) : ℂ) / 4 := by
  intro σ; change (embedding * σ.m * embeddingᴴ).traceRight 0 1 = _
  norm_num [Matrix.traceRight, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
    embedding, σ, equatorialKet, Ket.apply, MState.pure_apply, Complex.ext_iff, Complex.mul_re,
    Complex.mul_im, map_ofNat]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [congrArg (fun x : ℝ ↦ x * Real.sqrt 2) h]

-- The economical witness is not a universal cloner: for the south pole |1⟩ the two
-- marginals are maximally mixed and both overlaps are 1/2.
example : let σ := MState.pure (Ket.basis 1 : Ket Q)
    (cloner σ).traceRight.exp_val σ.M = 1/2 ∧ (cloner σ).traceLeft.exp_val σ.M = 1/2 := by
  intro σ; constructor <;> rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
  · change (((embedding * σ.m * embeddingᴴ).traceRight * σ.m).trace).re = _
    norm_num [embedding, σ, Ket.basis, Ket.apply, MState.pure_apply, Matrix.trace,
      Matrix.traceRight, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, map_ofNat]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · change (((embedding * σ.m * embeddingᴴ).traceLeft * σ.m).trace).re = _
    norm_num [embedding, σ, Ket.basis, Ket.apply, MState.pure_apply, Matrix.trace, Matrix.traceLeft,
      Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, map_ofNat]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end EquatorialQubitCloningExamples
