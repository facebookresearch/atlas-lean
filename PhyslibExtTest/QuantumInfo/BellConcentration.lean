/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.BellConcentration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open BellConcentration Matrix Complex
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace BellConcentrationExamples

private abbrev Q := Fin 2
private abbrev M := Matrix Q Q ℂ
private def psi : Ket (Q × Q) := ⟨fun p ↦ (!![0, 3/5; 4*I/5, 0] : M) p.1 p.2, by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, map_ofNat]⟩

-- A complex superposition of |01⟩ and |10⟩. The larger squared Schmidt coefficient is
-- the second diagonal entry, so confusing it with the smaller reverses the answer.
example : IsGreatest {p : ℝ | ∃ t : Protocol 2 2, t.successProbability (coefficientMatrix psi) = p}
    (18/25) := by
  have h := (bell_concentration psi).1
  have he := (branch_budget psi .stop).2.2
  let X := coefficientMatrix psi
  have hg : X * Xᴴ = Matrix.diagonal (![9/25,16/25] : Q → ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, coefficientMatrix, psi, Ket.apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]
  have hw : branchWeight X = 1 := (branch_budget psi .stop).1
  change branchWeight X - ‖X * Xᴴ‖ = smallerSchmidtWeight psi at he
  rw [hw, hg, Matrix.l2_opNorm_diagonal] at he
  have hn : ‖(![9/25,16/25] : Q → ℂ)‖ = 16/25 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr; intro i; fin_cases i <;> norm_num
    · simpa using (norm_le_pi_norm (![9/25,16/25] : Q → ℂ) 1)
  rw [hn] at he; convert h using 1; linarith

private def phased : Ket (Q × Q) := ⟨fun p ↦
  (Matrix.diagonal (![(1+I)/2,(1-I)/2] : Q → ℂ)) p.1 p.2, by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]⟩

-- Bob's rectangular Kraus isometry enlarges a qubit into a qutrit and adds a relative i.
private def embed : Matrix (Fin 3) Q ℂ := !![1,0; 0,I; 0,0]
private lemma embed_tp : embedᴴ * embed = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [embed, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private def coin (j : Q) : M := ((if j = 0 then 3/5 else 4/5 : ℝ) : ℂ) • 1
private lemma coin_tp : ∑ j, (coin j)ᴴ * coin j = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [coin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, map_ofNat]

private def park : Protocol 2 2 :=
  .bob 1 (fun _ ↦ 3) (fun _ ↦ embed) (by simpa using embed_tp) (fun _ ↦ .stop)
private def adaptive : Protocol 2 2 :=
  .alice 2 (fun _ ↦ 2) coin coin_tp (fun j ↦ if j = 0 then .stop else park)

-- Alice stops on outcome zero; otherwise Bob parks his qubit in a qutrit. The latter branch
-- is still entangled but is not a two-qubit output. The sole successful leaf is not Φ⁺.
example : adaptive.successProbability (coefficientMatrix phased) = 9/25 := by
  let X := coefficientMatrix phased
  have gram : (coin 0 * X) * (coin 0 * X)ᴴ = (9/50 : ℂ) • (1 : M) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [coin, X, coefficientMatrix, phased, Ket.apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.ext_iff,
        Complex.mul_re, Complex.mul_im, map_ofNat]
  have hw : branchWeight (coin 0 * X) = 9/25 := by unfold branchWeight; rw [gram]; norm_num
  have hs : IsBell (coin 0 * X) := ⟨rfl, rfl, by rw [hw]; norm_num, by rw [hw, gram]; norm_num⟩
  have hn (Z : Matrix Q (Fin 3) ℂ) : ¬ IsBell Z := by simp [IsBell]
  change adaptive.successProbability X = _
  simp [Protocol.successProbability, adaptive, park, Protocol.leafSum, Fin.sum_univ_two, hs, hn, hw]

-- The matrix update for Bob is a transpose, not an adjoint. The phase distinguishes the two.
example : (coefficientMatrix phased * embedᵀ) 1 1 = (1+I)/2 := by
  norm_num [coefficientMatrix, phased, Ket.apply, Matrix.mul_apply, Fin.sum_univ_two, embed,
    Matrix.diagonal_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

-- The zero matrix obeys the unnormalized marginal equation but is not successful. At the
-- product endpoint, even an adaptive protocol has zero success probability.
example : ¬ IsBell (0 : M) := by simp [IsBell, branchWeight]

example : IsGreatest {p : ℝ | ∃ t : Protocol 2 2,
    t.successProbability (coefficientMatrix (Ket.basis (0,0) : Ket (Q × Q))) = p} 0 := by
  let φ : Ket (Q × Q) := Ket.basis (0,0)
  have he := (branch_budget φ .stop).2.2
  let X := coefficientMatrix φ
  have hg : X * Xᴴ = Matrix.diagonal (![1,0] : Q → ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, coefficientMatrix, φ, Ket.basis, Ket.apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Prod.ext_iff]
  change branchWeight X - ‖X * Xᴴ‖ = smallerSchmidtWeight φ at he
  rw [show branchWeight X = 1 from (branch_budget φ .stop).1, hg, Matrix.l2_opNorm_diagonal] at he
  have hn : ‖(![1,0] : Q → ℂ)‖ = 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro i; fin_cases i <;> norm_num
    · simpa using (norm_le_pi_norm (![1,0] : Q → ℂ) 0)
  rw [hn] at he; convert (bell_concentration φ).1 using 1; linarith

end BellConcentrationExamples
