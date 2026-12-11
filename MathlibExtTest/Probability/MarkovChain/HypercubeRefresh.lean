/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.HypercubeRefresh
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Boundary cases for the coordinate-refresh walk -/

open MathlibExt.Probability.MarkovMixing MathlibExt.Probability.HypercubeRefresh
open scoped BigOperators

namespace MathlibExtTest.Probability.HypercubeRefresh

-- One coordinate is overwritten even if the fresh fair bit equals the previous value.
private theorem one_step (x y : Fin 1 → Bool) : transition 1 x y = 1 / 2 := by
  have h (i : Fin 1) (b : Bool) : Function.update x i b = y ↔ b = y i := by
    rw [Function.update_eq_iff]
    exact and_iff_left (fun j hj ↦ (hj (Subsingleton.elim j i)).elim)
  simp only [transition, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, h]
  norm_num [Finset.sum_ite_eq']

-- A point mass on two vertices is 1/2 from uniform before the first step, and exact after it.
private theorem one_zero (x : Fin 1 → Bool) :
    tvRow (transition 1 ^ 0) (fun _ ↦ 1 / 2) x = 1 / 2 := by
  have h (z : Fin 1 → Bool) : |(if x = z then (1 : ℝ) else 0) - 1 / 2| = 1 / 2 := by
    split <;> norm_num
  simp only [tvRow, pow_zero, Matrix.one_apply, h, Finset.sum_const, Finset.card_univ]
  norm_num

example : IsLeast {t : ℕ | ∀ x, tvRow (transition 1 ^ t) (fun _ ↦ 1 / 2) x ≤ 2 / 5} 1 := by
  constructor
  · intro x
    norm_num [tvRow, one_step]
  · intro t ht
    by_contra! h
    obtain rfl : t = 0 := by omega
    have h0 := ht (fun _ ↦ false)
    rw [one_zero] at h0
    norm_num at h0

-- If the tolerance exceeds the dimension, its real log bound can be negative.
example : ⌈(1 : ℝ) * Real.log 1 + 1 * Real.log (1 / 5)⌉₊ = 0 := by
  apply Nat.ceil_eq_zero.mpr
  simpa using Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 : ℝ) / 5 ≤ 1)

private def origin : Fin 2 → Bool := fun _ ↦ false
private def neighbor : Fin 2 → Bool := fun i ↦ decide (i = 0)
private def antipode : Fin 2 → Bool := fun _ ↦ true

-- At an actual two-dimensional vertex: half stays, a specified neighbor receives one quarter,
-- and the opposite corner cannot be reached in one step.
example : transition 2 origin origin = 1 / 2 ∧ transition 2 origin neighbor = 1 / 4 ∧
    transition 2 origin antipode = 0 := by
  have hself : (Finset.univ.filter (fun a : Fin 2 × Bool ↦ a.2 = false)).card = 2 := by decide
  have hneighbor : (Finset.univ.filter (fun a : Fin 2 × Bool ↦
      a.2 = decide (a.1 = 0) ∧ 0 = a.1)).card = 1 := by decide
  norm_num [transition, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fin.sum_univ_succ,
    origin, neighbor, antipode, Function.update_eq_iff, Fin.forall_fin_succ, hself, hneighbor]

end MathlibExtTest.Probability.HypercubeRefresh
