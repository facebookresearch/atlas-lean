/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits

/-! # Finite Gibbs optimality and temperature limits: exact examples -/

open Filter Finset Real Topology

noncomputable section

-- A simplex vertex loses strictly to the softmax, even when the linear cost is constant.
example : entropyRegularizedCost 2 (fun _ : Fin 2 => 0) (softmax (fun _ => -0 / 2)) <
    entropyRegularizedCost 2 (fun _ : Fin 2 => 0) ![1, 0] := by
  let c := fun _ : Fin 2 => (0 : ℝ)
  obtain ⟨hle, he⟩ := softmax_minimizes_entropyRegularizedCost (by norm_num : (0 : ℝ) < 2) c
    ![1, 0] (by intro k; fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_two])
  refine lt_of_le_of_ne hle fun h => ?_
  have h₁ := congrFun (he.mp h.symm) (1 : Fin 2)
  have hpos := softmax_pos (fun j => -c j / 2) 1
  norm_num at h₁
  linarith

-- The cost gap at a simplex vertex is the temperature times log 2, not just log 2.
example : let c := fun _ : Fin 2 => (0 : ℝ)
    entropyRegularizedCost 3 c ![1, 0] - entropyRegularizedCost 3 c (softmax (fun j => -c j / 3)) =
      3 * log 2 := by
  dsimp only
  rw [entropyRegularizedCost_sub_softmax (by norm_num : (0 : ℝ) < 3) _ _
    (by norm_num [Fin.sum_univ_two])]
  norm_num [softmax, Fin.sum_univ_two]

-- At zero temperature Lean's total division gives uniform weights, not a minimizer of this cost.
example : entropyRegularizedCost 0 (![0, 2] : Fin 2 → ℝ) ![1, 0] <
    entropyRegularizedCost 0 (![0, 2] : Fin 2 → ℝ)
      (softmax (fun j => -(![0, 2] : Fin 2 → ℝ) j / 0)) := by
  norm_num [entropyRegularizedCost, softmax, Fin.sum_univ_two]

-- Unequal costs become uniform at infinite temperature.
example (k : Fin 3) : Tendsto (fun σ => softmax (fun j => -(![2, -1, 4] : Fin 3 → ℝ) j / σ) k)
    atTop (𝓝 (1/3 : ℝ)) := by
  simpa [one_div] using tendsto_softmax_neg_div_atTop (![2, -1, 4] : Fin 3 → ℝ) k

-- Unique minimum at the middle coordinate: the cold distribution is (0, 1, 0).
example (k : Fin 3) : Tendsto (fun σ => softmax (fun j => -(![2, -1, 4] : Fin 3 → ℝ) j / σ) k)
    (𝓝[>] 0) (𝓝 ((![0, 1, 0] : Fin 3 → ℝ) k)) := by
  let c : Fin 3 → ℝ := ![2, -1, 4]
  have hs (d : DecidablePred (fun j => ∀ l, c j ≤ c l)) :
      @Finset.filter _ _ d univ = {1} := by
    ext j
    fin_cases j <;> norm_num [c, Fin.forall_fin_succ]
  have h := tendsto_softmax_neg_div_nhdsGT_zero c k
  simp only [hs] at h
  fin_cases k <;> norm_num [c, Fin.forall_fin_succ] at h ⊢ <;> exact h

-- Two minima at a nonzero cost: both receive 1/2, the other coordinate receives zero.
example (k : Fin 3) : Tendsto (fun σ => softmax (fun j => -(![2, 1, 1] : Fin 3 → ℝ) j / σ) k)
    (𝓝[>] 0) (𝓝 ((![0, 1/2, 1/2] : Fin 3 → ℝ) k)) := by
  let c : Fin 3 → ℝ := ![2, 1, 1]
  have hs (d : DecidablePred (fun j => ∀ l, c j ≤ c l)) :
      @Finset.filter _ _ d univ = {1, 2} := by
    ext j
    fin_cases j <;> norm_num [c, Fin.forall_fin_succ]
  have h := tendsto_softmax_neg_div_nhdsGT_zero c k
  simp only [hs] at h
  fin_cases k <;> norm_num [c, Fin.forall_fin_succ] at h ⊢ <;> exact h

-- Strict Gibbs inequality for `p = (1/2, 1/2)` and `q = (1/4, 3/4)`.
example :
    1 / 2 * log (1 / 4) + 1 / 2 * log (3 / 4) < 1 / 2 * log (1 / 2) + 1 / 2 * log (1 / 2 : ℝ) := by
  have h := sum_mul_log_lt_sum_mul_log_of_ne (p := ![1 / 2, 1 / 2]) (q := ![1 / 4, 3 / 4])
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i hi => by fin_cases i <;> norm_num at hi) (by norm_num [Fin.sum_univ_two])
    (fun h => by have := congrFun h 0; norm_num at this)
  simpa [Fin.sum_univ_two] using h

-- A zero weight: `p = (1, 0)` against `q = (1/2, 1/2)` gives `log (1/2) < 0`.
example : log (1 / 2 : ℝ) < 0 := by
  have h := sum_mul_log_lt_sum_mul_log_of_ne (p := ![1, 0]) (q := ![1 / 2, 1 / 2])
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i hi => by fin_cases i <;> norm_num at hi) (by norm_num [Fin.sum_univ_two])
    (fun h => by have := congrFun h 0; norm_num at this)
  simpa [Fin.sum_univ_two] using h

-- Equal total mass is needed: for `p = (1, 1)` and `q = (2, 2)` the inequality is reversed.
example : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * log ((![1, 1] : Fin 2 → ℝ) i) <
    ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * log ((![2, 2] : Fin 2 → ℝ) i) := by
  have := log_pos (by norm_num : (1 : ℝ) < 2)
  simp [Fin.sum_univ_two]
  linarith
