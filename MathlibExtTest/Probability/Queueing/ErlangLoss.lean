/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.Queueing.ErlangLoss

/-! # Tests for Erlang's loss formula -/

open scoped BigOperators
open ProbabilityTheory

-- No arrivals: solve the balance and normalization equations directly for one circuit.
example (π : Fin 2 → ℝ) :
    ((∀ j, 0 ≤ π j) ∧ (∑ j, π j) = 1 ∧ (0 : ℝ) * π 0 = 3 * π 1) ↔
      π 0 = 1 ∧ π 1 = 0 := by
  rw [Fin.sum_univ_two]
  constructor
  · rintro ⟨_, hsum, hbal⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun j ↦ ?_, by norm_num [h0, h1], by norm_num [h1]⟩
    fin_cases j <;> norm_num [h0, h1]

-- Two circuits at offered traffic 2: the two balance equations and normalization
-- independently give masses 1/5, 2/5 and 2/5, with 2/5 at capacity.
example (π : Fin 3 → ℝ) :
    ((∀ j, 0 ≤ π j) ∧ (∑ j, π j) = 1 ∧ 6 * π 0 = 3 * π 1 ∧ 6 * π 1 = 6 * π 2) ↔
      π 0 = 1 / 5 ∧ π 1 = 2 / 5 ∧ π 2 = 2 / 5 := by
  rw [Fin.sum_univ_three]
  constructor
  · rintro ⟨_, hsum, h01, h12⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun j ↦ ?_, by norm_num [h0, h1, h2], by norm_num [h0, h1], by norm_num [h1, h2]⟩
    fin_cases j <;> norm_num [h0, h1, h2]

-- Compute the normalized formula independently, including the weight `0^0 = 1`.
example :
    let w : Fin 2 → ℝ := fun i ↦ (0 / 3 : ℝ) ^ i.val / i.val.factorial
    w 0 / (∑ i, w i) = 1 ∧ w 1 / (∑ i, w i) = 0 := by
  norm_num [Fin.sum_univ_two, Nat.factorial_succ]

example :
    let w : Fin 3 → ℝ := fun i ↦ (6 / 3 : ℝ) ^ i.val / i.val.factorial
    w 0 / (∑ i, w i) = 1 / 5 ∧ w 1 / (∑ i, w i) = 2 / 5 ∧
      w 2 / (∑ i, w i) = 2 / 5 := by
  norm_num [Fin.sum_univ_three, Nat.factorial_succ]

-- A client reads off the full-state probability, using the general formula.
example (π : Fin 3 → ℝ) (hnonneg : ∀ j, 0 ≤ π j) (hsum : ∑ j, π j = 1)
    (hbal : ∀ i : Fin 2, 6 * π i.castSucc = (i.succ.val : ℝ) * 3 * π i.succ) :
    π (Fin.last 2) = 2 / 5 := by
  have h := (erlang_loss_balance_iff 2 (by decide) (arrival := 6) (service := 3) (by norm_num)
    (by norm_num) π).mp ⟨hnonneg, hsum, hbal⟩ (Fin.last 2)
  change π (Fin.last 2) =
    ((6 / 3 : ℝ) ^ 2 / (2 : ℕ).factorial) /
      (∑ i : Fin 3, (6 / 3 : ℝ) ^ i.val / i.val.factorial) at h
  norm_num [Fin.sum_univ_three, Nat.factorial_succ] at h
  exact h
