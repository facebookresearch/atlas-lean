/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.RankOneMarkovLyapunov
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-! # Random products with two fair environments -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology Set
open scoped Matrix.Norms.Operator ENNReal
open WantedExt.Biology.RankOneMarkovLyapunovWanted

namespace DomainsTest.Biology.Dynamics.RankOneMarkovLyapunov

private abbrev S := Fin 2
private abbrev Ω := ℕ → S
private noncomputable abbrev coin := uniformOn (univ : Set S)
private noncomputable abbrev path := Measure.infinitePi (fun _ : ℕ => coin)
private abbrev env (n : ℕ) (ω : Ω) := ω n

private lemma fair (n : ℕ) (i : ℕ → S) : path {ω | ∀ k ≤ n, env k ω = i k} =
    ENNReal.ofReal (environmentWeight (1 / 2) (1 / 2) (i 0) *
      ∏ k ∈ range n, environmentTransition (1 / 2) (1 / 2) (i k) (i (k + 1))) := by
  have W (a : S) : environmentWeight (1 / 2) (1 / 2) a = 1 / 2 := by
    unfold environmentWeight; split_ifs <;> norm_num
  have P (a b : S) : environmentTransition (1 / 2) (1 / 2) a b = 1 / 2 := by
    unfold environmentTransition; split_ifs <;> norm_num
  have event : {ω : Ω | ∀ k ≤ n, env k ω = i k} =
      (↑(range (n + 1)) : Set ℕ).pi (fun k => {i k}) := by
    ext ω; simp [Set.mem_pi]
  rw [event, Measure.infinitePi_pi (fun _ : ℕ => coin) (fun k _ => measurableSet_singleton (i k))]
  have mass (k : ℕ) : coin {i k} = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [coin, uniformOn_univ]
  simp only [mass, W, P, Finset.prod_const, card_range, pow_succ,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm]

private def u (e : S) : S → ℝ := fun j => if j = e then 1 else 0
private def v (e : S) : S → ℝ := if e = 0 then ![2, 1] else ![3, 2]
private def A (e : S) := vecMulVec (u e) (v e)

private lemma ranks (e : S) : (A e).rank = 1 := by
  apply le_antisymm (rank_vecMulVec_le _ _)
  let B := (A e).submatrix (fun _ : Fin 1 => e) (fun _ : Fin 1 => e)
  have he : A e e e = 2 := by fin_cases e <;> norm_num [A, vecMulVec, u, v]
  have hd : B.det ≠ 0 := by simp [B, he]
  have H := (A e).rank_submatrix_le (fun _ : Fin 1 => e) (fun _ : Fin 1 => e)
  change B.rank ≤ _ at H
  change 1 ≤ (A e).rank
  simpa [rank_of_det_ne_zero hd] using H

private lemma trace_A (i : S) : (A i).trace = 2 := by
  fin_cases i <;> norm_num [Matrix.trace, Matrix.diag, A, vecMulVec, Fin.sum_univ_two, u, v]

private lemma mixed : (A 0 * A 1).trace = 3 := by
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, A, vecMulVec, u, v]

private lemma nn (e i j : S) : 0 ≤ A e i j := by
  fin_cases e <;> fin_cases i <;> fin_cases j <;> norm_num [A, vecMulVec, u, v]

-- Positive but unequal cross pairings (1 and 3) make the trace correction nonzero.
example : ∀ᵐ ω ∂path, Tendsto (fun n => Real.log ‖meanMatrixProduct A (fun k => ω k) n‖ / (n : ℝ))
    atTop (𝓝 (Real.log 2 + (1 / 4) * Real.log (3 / 4))) := by
  have lim := (rank_one_markov_lyapunov_exponent path (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) env (fun k => measurable_pi_apply k) fair
    2 (by decide) A nn ranks (fun e => by rw [trace_A]; norm_num) (by rw [mixed]; norm_num)).1
  filter_upwards [lim] with ω h
  convert h using 2
  rw [mixed, trace_A, trace_A]; ring_nf

-- Reversing an actual length - two path changes the matrix entry, even though the
-- two mixed traces agree. The coordinate at zero is not a factor.
example : meanMatrixProduct A (fun k => if k = 1 then 0 else 1) 2 0 0 = 3 ∧
    meanMatrixProduct A (fun k => if k = 1 then 1 else 0) 2 0 0 = 0 := by
  norm_num [meanMatrixProduct, List.ofFn_succ, Matrix.mul_apply, Fin.sum_univ_two,
    A, vecMulVec, u, v]

-- A genuinely Markov example: state 0 is always left, while state 1 is left with
-- probability 1 / 3. Its stationary directed - switch frequency is 1 / 4, not 3 / 16
-- (the product of its stationary weights). The matrices are the same as above.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (I : ℕ → X → S) (hm : ∀ n, Measurable (I n))
    (law : ∀ n (i : ℕ → S), μ {ω | ∀ k ≤ n, I k ω = i k} =
      ENNReal.ofReal (environmentWeight 1 (1 / 3) (i 0) *
        ∏ k ∈ range n, environmentTransition 1 (1 / 3) (i k) (i (k + 1)))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Real.log ‖meanMatrixProduct A (fun k => I k ω) n‖ / (n : ℝ))
      atTop (𝓝 (Real.log 2 + (1 / 4) * Real.log (3 / 4))) := by
  have h := (rank_one_markov_lyapunov_exponent μ 1 (1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) I hm law 2 (by decide) A nn ranks
    (fun e => by rw [trace_A]; norm_num) (by rw [mixed]; norm_num)).1
  filter_upwards [h] with ω hω
  convert hω using 2
  rw [mixed, trace_A, trace_A]; ring_nf

-- Test the separate scalar conclusion, including the actual integral on the given sample space.
example : (∫ ω, Real.log (if env 0 ω = 0 then 2 else 8) ∂path) =
    (1 / 2) * Real.log 2 + (1 / 2) * Real.log 8 := by
  let z (e : S) : ℝ := if e = 0 then 2 else 8
  let M (e : S) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => z e
  have hp (e : S) : 0 < z e := by unfold z; split_ifs <;> norm_num
  have tr (e : S) : (M e).trace = z e := by simp [M, Matrix.trace, Matrix.diag]
  have rk (e : S) : (M e).rank = 1 := by
    have hd : (M e).det ≠ 0 := by rw [Matrix.det_fin_one]; exact (hp e).ne'
    rw [Matrix.rank_of_det_ne_zero hd]; simp
  have ht : 0 < (M 0 * M 1).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one]
    exact mul_pos (hp 0) (hp 1)
  obtain ⟨cor, eq⟩ := (rank_one_markov_lyapunov_exponent path (1 / 2) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) env (fun k => measurable_pi_apply k)
    fair 1 (by decide) M (fun e _ _ => (hp e).le) rk (fun e => (tr e) ▸ hp e) ht).2 rfl
  rw [cor, add_zero] at eq
  simp_rw [tr] at eq
  norm_num [z] at eq
  linarith

-- Opposite signs on the two factors preserve a scalar matrix but can make a cross
-- pairing negative. Positive mixed trace alone cannot fix the signs of arbitrary factors.
example : vecMulVec (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => (-1 : ℝ)) =
      vecMulVec (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) ∧
    (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 => (-1 : ℝ)) < 0 := by
  constructor
  · ext i j; norm_num [vecMulVec]
  · norm_num [dotProduct]

end DomainsTest.Biology.Dynamics.RankOneMarkovLyapunov
