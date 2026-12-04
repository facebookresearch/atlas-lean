/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Convex.FiniteTransportBallDuality
import MathlibExt.Probability.FiniteTransportCostSum

/-! Regression tests for the primal and dual optima of a two-site transport ball. -/

open scoped BigOperators Matrix
open MathlibExt.Analysis.Convex.RobustLinearProgramming (finite_transport_ball_duality)
open MathlibExt.Probability.FiniteTransport (transportCost transportCost_eq_sum_prod)

namespace MathlibExtTest.FiniteTransportBallDuality

private def p : Fin 2 → ℝ := ![1, 0]
private def loss : Fin 2 → ℝ := ![-1, 7]
private def cost : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 7, 0]

private def primalValues (r : ℝ) : Set ℝ :=
  {v | ∃ π : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ π i j) ∧
    (∀ i, ∑ j, π i j = p i) ∧ transportCost cost π ≤ r ∧ v = ∑ i, ∑ j, π i j * loss j}

private def dualValues (r : ℝ) : Set ℝ :=
  {v | ∃ (γ : ℝ) (s : Fin 2 → ℝ), 0 ≤ γ ∧
    (∀ i j, loss j - γ * cost i j ≤ s i) ∧ v = γ * r + ∑ i, p i * s i}

private theorem cost_formula (π : Matrix (Fin 2) (Fin 2) ℝ) :
    transportCost cost π = 2 * π 0 1 + 7 * π 1 0 := by
  rw [transportCost_eq_sum_prod, Fintype.sum_prod_type]
  norm_num [cost, Fin.sum_univ_two]

-- For budgets between 0 and 2, send r/2 mass from site 0 to site 1 and leave the rest in place.
-- The dual price 4 is the gain of 8 per unit mass divided by its forward transport cost of 2.
-- These witnesses and the bounds below do not use the theorem under test.
private theorem explicit_optima (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 2) :
    IsGreatest (primalValues r) (4 * r - 1) ∧ IsLeast (dualValues r) (4 * r - 1) := by
  let π : Matrix (Fin 2) (Fin 2) ℝ := !![1 - r / 2, r / 2; 0, 0]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨π, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [π] <;> linarith
    · intro i
      fin_cases i <;> norm_num [π, p, Fin.sum_univ_two]
    · rw [cost_formula]
      norm_num [π]
      linarith
    · norm_num [π, loss, Fin.sum_univ_two]
      ring
  · rintro v ⟨τ, hτ, hrows, hbudget, rfl⟩
    have h₀ := hrows 0
    have h₁ := hrows 1
    norm_num [Fin.sum_univ_two, p] at h₀ h₁
    rw [cost_formula] at hbudget
    norm_num [Fin.sum_univ_two, loss]
    linarith only [h₀, h₁, hbudget, hτ 1 0, hτ 1 1]
  · refine ⟨4, ![-1, 7], by norm_num, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [cost, loss]
    · norm_num [p, Fin.sum_univ_two, sub_eq_add_neg]
  · rintro v ⟨γ, s, _, hs, rfl⟩
    -- Weight the diagonal and forward inequalities by the two masses of the primal witness.
    have h₀ := hs 0 0
    have h₁ := hs 0 1
    norm_num [loss, cost] at h₀ h₁
    have hstay : 0 ≤ (1 - r / 2) * (s 0 + 1) :=
      mul_nonneg (by linarith only [hr']) (by linarith only [h₀])
    have hmove : 0 ≤ (r / 2) * (s 0 + 2 * γ - 7) :=
      mul_nonneg (by linarith only [hr]) (by linarith only [h₁])
    norm_num [Fin.sum_univ_two, p]
    nlinarith only [hstay, hmove]

example : IsGreatest (primalValues (1 / 2)) 1 ∧ IsLeast (dualValues (1 / 2)) 1 := by
  convert explicit_optima (1 / 2) (by norm_num) (by norm_num) using 1 <;> norm_num

example : IsGreatest (primalValues 0) (-1) ∧ IsLeast (dualValues 0) (-1) := by
  simpa using explicit_optima 0 le_rfl (by norm_num)

-- The entire mass can move for cost 2, so a budget of 8 is slack and has zero dual price.
example : IsGreatest (primalValues 8) 7 ∧ IsLeast (dualValues 8) 7 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨!![0, 1; 0, 0], ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · intro i
      fin_cases i <;> norm_num [p, Fin.sum_univ_two]
    · norm_num [cost_formula]
    · norm_num [loss, Fin.sum_univ_two]
  · rintro v ⟨π, hπ, hrows, _, rfl⟩
    have h₀ := hrows 0
    have h₁ := hrows 1
    norm_num [Fin.sum_univ_two, p] at h₀ h₁
    norm_num [Fin.sum_univ_two, loss]
    linarith only [h₀, h₁, hπ 0 0, hπ 1 0]
  · refine ⟨0, fun _ => 7, le_rfl, ?_, ?_⟩
    · intro i j
      fin_cases j <;> norm_num [loss]
    · norm_num [p, Fin.sum_univ_two]
  · rintro v ⟨γ, s, hγ, hs, rfl⟩
    have h := hs 0 1
    norm_num [loss, cost] at h
    norm_num [p, Fin.sum_univ_two]
    linarith only [h, hγ]

-- A client obtains both attained extrema from the public theorem, with the same exact value.
example : ∃ v, IsGreatest (primalValues (1 / 2)) v ∧ IsLeast (dualValues (1 / 2)) v ∧ v = 1 := by
  obtain ⟨v, (hv : IsGreatest (primalValues (1 / 2)) v),
      (hw : IsLeast (dualValues (1 / 2)) v)⟩ :=
    finite_transport_ball_duality p loss cost (1 / 2)
      (fun i => by fin_cases i <;> norm_num [p])
      (by norm_num [p, Fin.sum_univ_two])
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [cost])
      (fun i => by fin_cases i <;> norm_num [cost]) (by norm_num)
  refine ⟨v, hv, hw, hv.unique ?_⟩
  convert (explicit_optima (1 / 2) (by norm_num) (by norm_num)).1 using 1
  norm_num

-- The public duality theorem also gives both attained extrema at radius zero.
example : ∃ v, IsGreatest (primalValues 0) v ∧ IsLeast (dualValues 0) v ∧ v = -1 := by
  obtain ⟨v, (hv : IsGreatest (primalValues 0) v), (hw : IsLeast (dualValues 0) v)⟩ :=
    finite_transport_ball_duality p loss cost 0
      (fun i => by fin_cases i <;> norm_num [p])
      (by norm_num [p, Fin.sum_univ_two])
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [cost])
      (fun i => by fin_cases i <;> norm_num [cost]) le_rfl
  refine ⟨v, hv, hw, hv.unique ?_⟩
  simpa using (explicit_optima 0 le_rfl (by norm_num)).1

end MathlibExtTest.FiniteTransportBallDuality
