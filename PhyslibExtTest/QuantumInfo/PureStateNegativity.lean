/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PureStateNegativity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for pure-state negativity

A qubit–qutrit ket with unequal Schmidt coefficients tests both formulas and the
ordering of the extracted decomposition. Its complex phase distinguishes which
subsystem was transposed, something that the trace norm alone cannot detect.
-/

open Braket Matrix PhyslibExt.QuantumInfo.PureStateNegativity
open scoped ComplexConjugate

namespace PhyslibExtTest.QuantumInfo.PureStateNegativity

noncomputable section

/-- The ket `(3|00⟩ + 4i|11⟩)/5`, specified independently of its Schmidt frames. -/
private def psi : Ket (Fin 2 × Fin 3) where
  vec p := if p = (0, 0) then 3 / 5 else if p = (1, 1) then 4 / 5 * Complex.I else 0
  normalized' := by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, norm_mul, norm_div]

/-- The positive Schmidt coefficients in coordinate order (not decreasing order). -/
private def s : Fin 2 → ℝ := ![3 / 5, 4 / 5]

/-- The qubit frame includes the phase of the second amplitude. -/
private def U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- The qutrit frame consists of its first two coordinate columns. -/
private def V : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0]

private lemma U_isometry : U.Isometry := by
  change Uᴴ * U = 1
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_two, Complex.star_def]

private lemma V_isometry : V.Isometry := by
  change Vᴴ * V = 1
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_three]

private lemma pairSum_two (t : Fin 2 → ℝ) :
    (∑ i, ∑ j with i < j, t i * t j) = t 0 * t 1 := by
  norm_num [Finset.sum_filter, Fin.sum_univ_two]

/-- With these frames the public theorem gives both numerical values, without sorting. -/
private lemma psi_values :
    (partialTransposeLeft (MState.pure psi).m).traceNorm = 49 / 25 ∧
      negativity (MState.pure psi) = 12 / 25 := by
  have hs (k : Fin 2) : 0 ≤ s k := by fin_cases k <;> norm_num [s]
  have hψ (i : Fin 2) (j : Fin 3) : psi (i, j) = ∑ k, (s k : ℂ) * U i k * V j k := by
    fin_cases i <;> fin_cases j <;> norm_num [Ket.apply, psi, U, V, s, Fin.sum_univ_two]
  obtain ⟨ht, hn⟩ := pure_traceNorm_and_negativity psi U V s U_isometry V_isometry hs hψ
  rw [ht, hn]
  norm_num [Finset.sum_filter, Fin.sum_univ_two, s]

/-- Existence returns the *ordered* coefficients `(4/5, 3/5)` with matching frames. -/
private lemma psi_sorted_frames :
    ∃ (L : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 3) (Fin 2) ℂ),
      L.Isometry ∧ R.Isometry ∧ ∀ i j,
        psi (i, j) = (4 / 5 : ℂ) * L i 0 * R j 0 + (3 / 5 : ℂ) * L i 1 * R j 1 := by
  obtain ⟨L, R, t₀, ht, ha, hL, hR, he, hnorm, hneg⟩ := exists_schmidt_negativity psi
  let t : Fin 2 → ℝ := t₀
  change (partialTransposeLeft (MState.pure psi).m).traceNorm = (∑ k, t k) ^ 2 at hnorm
  change negativity (MState.pure psi) = ∑ i, ∑ j with i < j, t i * t j at hneg
  change ∀ k, 0 ≤ t k at ht
  change Antitone t at ha
  rw [psi_values.1, Fin.sum_univ_two] at hnorm
  rw [psi_values.2, pairSum_two] at hneg
  have hsum : t 0 + t 1 = 7 / 5 := by
    apply (sq_eq_sq₀ (add_nonneg (ht 0) (ht 1)) (by norm_num)).mp
    linarith
  have hdiff : t 0 - t 1 = 1 / 5 := by
    apply (sq_eq_sq₀ (sub_nonneg.mpr (ha (show (0 : Fin 2) ≤ 1 by decide))) (by norm_num)).mp
    nlinarith
  refine ⟨L, R, hL, hR, fun i j ↦ ?_⟩
  have hh := he i j
  change psi (i, j) = ∑ k : Fin 2, (t k : ℂ) * L i k * R j k at hh
  rw [Fin.sum_univ_two, show t 0 = 4 / 5 by linarith, show t 1 = 3 / 5 by linarith] at hh
  simpa using hh

/-- An independent rank check: the first two columns form an invertible minor. -/
private lemma psi_rank : (Matrix.of fun i j ↦ psi (i, j)).rank = 2 := by
  let A := Matrix.of fun i j ↦ psi (i, j)
  have hd : (A.submatrix id Fin.castSucc).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change (3 / 5 : ℂ) * (4 / 5 * Complex.I) - 0 * 0 ≠ 0
    norm_num
  exact le_antisymm A.rank_le_card_height
    ((Matrix.rank_of_det_ne_zero hd).symm.le.trans (A.rank_submatrix_le id Fin.castSucc))

example : psi.IsEntangled := by
  intro hp
  have h := (MState.Ket.IsProd_iff_rank_eq_one psi).mp hp
  rw [psi_rank] at h
  contradiction

/-- The first partial transpose has positive imaginary part at this entry. -/
private lemma firstPT_entry :
    partialTransposeLeft (MState.pure psi).m (0, 1) (1, 0) = 12 / 25 * Complex.I := by
  change (4 / 5 * Complex.I) * conj (3 / 5 : ℂ) = _
  rw [map_div₀, map_ofNat, map_ofNat]
  ring

example : partialTransposeLeft (MState.pure psi).m (1, 0) (0, 1) =
    conj (partialTransposeLeft (MState.pure psi).m (0, 1) (1, 0)) := by
  change (3 / 5 : ℂ) * conj (4 / 5 * Complex.I) = conj ((4 / 5 * Complex.I) * conj (3 / 5))
  simp [mul_comm]

/-- Negative control: transposing the qutrit gives the opposite imaginary part. -/
private lemma firstPT_ne_secondPT : partialTransposeLeft (MState.pure psi).m ≠
    Matrix.of (fun p q ↦ (MState.pure psi).m (p.1, q.2) (q.1, p.2)) := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ ↦
    (A (0, 1) (1, 0)).im) h
  change ((4 / 5 * Complex.I) * conj (3 / 5 : ℂ)).im =
    ((3 / 5 : ℂ) * conj (4 / 5 * Complex.I)).im at he
  norm_num [map_mul, map_div₀, map_ofNat, Complex.mul_im,
    Complex.div_natCast_re, Complex.div_natCast_im] at he

/-- Omitting partial transposition instead gives trace norm one, not `49/25`. -/
example : (MState.pure psi).m.traceNorm = 1 ∧
    (MState.pure psi).m.traceNorm < (partialTransposeLeft (MState.pure psi).m).traceNorm := by
  rw [MState.traceNorm_eq_one, psi_values.1]
  norm_num

/-- A product ket on the same system, tested with a zero-padded Schmidt expansion. -/
example : negativity (MState.pure ((Ket.basis (0 : Fin 2)).prod (Ket.basis (0 : Fin 3)))) = 0 := by
  let φ := (Ket.basis (0 : Fin 2)).prod (Ket.basis (0 : Fin 3))
  let t : Fin 2 → ℝ := ![1, 0]
  have ht (k : Fin 2) : 0 ≤ t k := by fin_cases k <;> norm_num [t]
  have he (i : Fin 2) (j : Fin 3) : φ (i, j) = ∑ k, (t k : ℂ) * U i k * V j k := by
    fin_cases i <;> fin_cases j <;>
      norm_num [φ, Ket.apply, Ket.prod, Ket.basis, t, U, V, Fin.sum_univ_two]
  rw [(pure_traceNorm_and_negativity φ U V t U_isometry V_isometry ht he).2]
  norm_num [Finset.sum_filter, Fin.sum_univ_two, t]

/-- In a Bell state the two equal Schmidt coefficients yield trace norm two and negativity `1/2`. -/
example : (partialTransposeLeft (MState.pure (Ket.MES (Fin 2))).m).traceNorm = 2 ∧
    negativity (MState.pure (Ket.MES (Fin 2))) = 1 / 2 := by
  let t : Fin 2 → ℝ := fun _ ↦ 1 / Real.sqrt 2
  let E : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hE : E.Isometry := by simp [Matrix.Isometry, E]
  have he (i j : Fin 2) : (Ket.MES (Fin 2)) (i, j) = ∑ k, (t k : ℂ) * E i k * E j k := by
    fin_cases i <;> fin_cases j <;>
      norm_num [Ket.apply, Ket.MES, E, t, Matrix.one_apply, Fin.sum_univ_two]
  obtain ⟨hn, hneg⟩ := pure_traceNorm_and_negativity (Ket.MES (Fin 2)) E E t hE hE
    (fun _ ↦ by dsimp [t]; positivity) he
  rw [hn, hneg]
  constructor
  · rw [Fin.sum_univ_two]
    dsimp [t]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [pairSum_two]
    dsimp [t]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end

end PhyslibExtTest.QuantumInfo.PureStateNegativity
