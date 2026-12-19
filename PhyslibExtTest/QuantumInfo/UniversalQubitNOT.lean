/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.UniversalQubitNOT

noncomputable section
open Matrix PhyslibExt.QuantumInfo.UniversalQubitNOT
open scoped Matrix ComplexOrder MatrixOrder
namespace PhyslibExtTest.QuantumInfo.UniversalQubitNOT

/-- A qubit whose symmetric square has both an imaginary amplitude and a negative amplitude. -/
private def phased : Ket Qubit where
  vec := ![3 / 5, 4 * Complex.I / 5]
  normalized' := by norm_num [Fin.sum_univ_two, norm_div, norm_mul]

example : (symmetricCopies 2 phased).vec =
    ![9 / 25, (Real.sqrt 2 : ℂ) * (12 * Complex.I / 25), -16 / 25] := by
  ext i; fin_cases i <;> change symmetricCopies 2 phased _ = _ <;>
    rw [symmetricCopies_apply] <;> norm_num [phased, Ket.apply, Complex.I_sq] <;>
    ring_nf; norm_num [Complex.I_sq]

/-- A single input copy is the original ket in the two Dicke coordinates. -/
private lemma one_copy (ψ : Ket Qubit) : symmetricCopies 1 ψ = ψ := by
  ext i; fin_cases i <;> rw [symmetricCopies_apply] <;> norm_num

/-- Explicit one-copy Choi certificate: proportional to the complement of the Bell projector. -/
private abbrev bell := (MState.pure (Ket.MES Qubit)).m
private def C := (2 / 3 : ℝ) • (1 - bell)
private lemma ent (a b c d : Qubit) : bell (a, b) (c, d) = if a = b ∧ c = d then 1 / 2 else 0 := by
  change (MState.pure (Ket.MES Qubit)).m (a, b) (c, d) = _; rw [MState.pure_apply]
  simp only [Ket.MES, Ket.apply]; split_ifs <;>
    simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
private def inverter : CPTPMap Qubit Qubit := CPTPMap.CPTP_of_choi_PSD_Tr (M := C)
  ((HermitianMat.zero_le_iff.mp (sub_nonneg.mpr (MState.pure (Ket.MES Qubit)).le_one)).smul
    (show 0 ≤ (2 / 3 : ℝ) by norm_num)) (by
    ext i j; change (∑ q : Qubit, C (q, i) (q, j)) = _
    simp only [C, Matrix.smul_apply, Matrix.sub_apply, ent]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, Qubit, Matrix.one_apply, Complex.real_smul])
private lemma out (ψ : Ket Qubit) : (inverter (MState.pure ψ)).m =
    (1 / 3 : ℂ) • ((2 : ℂ) • (1 : Matrix Qubit Qubit ℂ) - (MState.pure ψ).m) := by
  let R := (MState.pure ψ).m
  have eq : (inverter (MState.pure ψ)).m = MatrixMap.of_choi_matrix C R := rfl
  have tr : R 0 0 + R 1 1 = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using (MState.pure ψ).tr'
  rw [eq]; ext i j
  change (∑ a, ∑ b, R a b * C (i, a) (j, b)) =
    (1 / 3 : ℂ) * ((2 : ℂ) * (1 : Matrix Qubit Qubit ℂ) i j - R i j)
  simp only [C, Matrix.smul_apply, Matrix.sub_apply, ent, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [Qubit, Matrix.one_apply, Complex.real_smul] <;>
    first | (ring; done) | linear_combination (2 / 3 : ℂ) * tr

-- This explicit gate, not merely an optimizer chosen by the theorem, has fidelity 2/3 even on
-- inputs with a nonreal relative phase. The universal bound shows no channel can improve it.
example (ψ : Ket Qubit) :
    ((inverter (MState.pure (symmetricCopies 1 ψ))).m * (1 - (MState.pure ψ).m)).trace.re =
      2 / 3 := by
  rw [one_copy, out, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, MState.pure_mul_self, show (MState.pure ψ).M.mat = (MState.pure ψ).m from rfl,
    sub_self, sub_zero, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    (MState.pure ψ).tr']; norm_num [Qubit]

example : IsGreatest {v | ∃ Λ : CPTPMap (Fin 3) Qubit,
    v = ⨅ ψ : Ket Qubit,
      ((Λ (MState.pure (symmetricCopies 2 ψ))).m * (1 - (MState.pure ψ).m)).trace.re} (3 / 4) := by
  convert (optimal_universal_not 2).1 using 1; norm_num

end PhyslibExtTest.QuantumInfo.UniversalQubitNOT
