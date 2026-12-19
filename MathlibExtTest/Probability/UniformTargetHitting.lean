/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UniformTargetHitting
import Mathlib.Tactic

/-! # Zero-step convention on a lazy chain and a periodic directed cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2 pp. 35–36 and §2.5 Problem 2.10 pp. 44–45 give
hitting-time context. The exact means and random-target constants below are derived examples. -/

open Finset Matrix MathlibExt.Probability.UniformTargetHitting

private noncomputable def Q : Matrix Bool Bool ℝ := fun i j ↦ if i = j then 3 / 4 else 1 / 4
private lemma ds : Q ∈ doublyStochastic ℝ Bool := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · unfold Q; split <;> norm_num
  all_goals casesm Bool <;> norm_num [Q]
private lemma reach (i j : Bool) : ∃ n : ℕ, 0 < (Q ^ n) i j := by
  use 1; cases i <;> cases j <;> norm_num [Q]
private lemma lazyMean (i j : Bool) : mean Q i j = if i = j then 0 else 4 := by
  let f (x : Bool) : ℝ := if x = j then 0 else 4
  have e := ((first_step Q ds reach j).2 f).mpr ⟨by simp [f], by
    intro k hk; cases k <;> cases j <;> norm_num [f, Q, mulVec, dotProduct] at *⟩
  exact (congrFun e i).symm

example : mean Q false true + mean Q true false = 8 ∧ (fundamental Q).trace = 3 := by
  have e := random_target Q ds reach false
  norm_num [lazyMean] at e ⊢; linarith

private def C : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ if i + 1 = j then 1 else 0
private lemma cds : C ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · unfold C; split <;> norm_num
  · fin_cases i <;> norm_num [C, Fin.sum_univ_three]
  · fin_cases j <;> norm_num [C, Fin.sum_univ_three] <;> decide +kernel
private lemma cr (i j : Fin 3) : ∃ n : ℕ, 0 < (C ^ n) i j := by
  use if i = j then 0 else if i + 1 = j then 1 else 2
  fin_cases i <;> fin_cases j <;> norm_num [C, sq, Matrix.mul_apply, Fin.sum_univ_three]
example (i : Fin 3) : (∑ j, mean C i j) / 3 = 1 := by
  have h (j : Fin 3) : (fun k => if k = j then 0 else if k + 1 = j then 1 else 2) =
      (fun k ↦ mean C k j) := ((first_step C cds cr j).2 _).mpr ⟨by simp, by
    intro k hk; fin_cases k <;> fin_cases j <;>
      norm_num [C, mulVec, dotProduct, Fin.sum_univ_three] at *⟩
  simp_rw [← congrFun (h _) i]; fin_cases i <;> norm_num [Fin.sum_univ_three]

-- The target can be visited strictly before the final vertex, and time zero counts as a hit.
example : clipped true false 3 ![false, true, false] = 2 ∧ clipped true true 1 ![false] = 0 := by
  decide +kernel
