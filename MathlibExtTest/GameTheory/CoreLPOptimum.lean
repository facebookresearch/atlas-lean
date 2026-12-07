/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoreLPOptimum
import MathlibExt.GameTheory.CoreDualCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.ApproximateCore

/-! ## Attained optimum strictly below the grand cost

Three clients: every nonempty proper coalition costs 1 and the grand coalition costs 2. The share
profile `(1/2, 1/2, 1/2)` and half-weights on the three pairs both have value `3/2`,
so the attained optimum is `3/2 < 2`, and no share vector recovers the full cost. -/

private noncomputable def threeClients : CoopGame (Fin 3) where
  charFun S := if S.ncard = 0 then 0 else if S.ncard = 3 then 2 else 1
  empty := by simp

private theorem threeClients_apply (S : Finset (Fin 3)) :
    threeClients.charFun ↑S = if S.card = 0 then 0 else if S.card = 3 then 2 else 1 := by
  simp [threeClients, Set.ncard_coe_finset]

private noncomputable def halves : Fin 3 → ℝ := fun _ => 1 / 2

private noncomputable def pairs (S : Finset (Fin 3)) : ℝ := if S.card = 2 then 1 / 2 else 0

private theorem halves_feasible :
    ∀ S : Finset (Fin 3), (∑ i ∈ S, halves i) ≤ threeClients.charFun ↑S := by
  intro S
  have hle : S.card ≤ 3 := by simpa using S.card_le_univ
  rw [threeClients_apply]
  simp only [halves, sum_const, nsmul_eq_mul]
  interval_cases h : S.card <;> norm_num

private theorem pairs_balanced : IsBalancedWeights pairs := by
  refine ⟨by simp [pairs], fun S => ?_, fun i => ?_⟩
  · unfold pairs
    split <;> norm_num
  · have hcount : ((univ.filter (fun S : Finset (Fin 3) => i ∈ S)).filter
        (fun S => S.card = 2)).card = 2 := by
      revert i
      decide
    rw [show (∑ S ∈ univ.filter (fun S : Finset (Fin 3) => i ∈ S), pairs S) =
        ∑ S ∈ (univ.filter (fun S : Finset (Fin 3) => i ∈ S)).filter (fun S => S.card = 2),
          (1 / 2 : ℝ) by
      rw [sum_filter (p := fun S : Finset (Fin 3) => S.card = 2)]; rfl, sum_const, hcount]
    norm_num

private theorem pairs_cost : ∑ S, pairs S * threeClients.charFun ↑S = 3 / 2 := by
  have hcount : (univ.filter (fun S : Finset (Fin 3) => S.card = 2)).card = 3 := by decide
  calc
    ∑ S, pairs S * threeClients.charFun ↑S = ∑ S : Finset (Fin 3),
        if S.card = 2 then (1 / 2 : ℝ) else 0 := by
      refine sum_congr rfl fun S _ => ?_
      rw [threeClients_apply]
      by_cases h : S.card = 2 <;> simp [pairs, h]
    _ = 3 / 2 := by
      rw [← sum_filter, sum_const, hcount]
      norm_num

-- The common optimum is the explicit value `3/2`.
example : ∃ v : ℝ,
    IsGreatest {t | ∃ x : Fin 3 → ℝ, (∀ S : Finset (Fin 3), (∑ i ∈ S, x i) ≤
      threeClients.charFun ↑S) ∧ t = ∑ i, x i} v ∧
    IsLeast {t | ∃ w : Finset (Fin 3) → ℝ, IsBalancedWeights w ∧
      t = ∑ S, w S * threeClients.charFun ↑S} v ∧ v = 3 / 2 := by
  obtain ⟨v, hmax, hmin⟩ := costCoreLP_optimum_attained threeClients
  refine ⟨v, hmax, hmin, le_antisymm ?_ ?_⟩
  · exact pairs_cost ▸ hmin.2 ⟨pairs, pairs_balanced, rfl⟩
  · refine hmax.2 ⟨halves, halves_feasible, ?_⟩
    simp [halves]
    norm_num

-- The optimum is attained, yet the full-budget program is infeasible.
example : ¬ ∃ x : Fin 3 → ℝ, IsGammaCore threeClients 1 x := by
  rintro ⟨x, hx⟩
  obtain ⟨v, hmax, hmin⟩ := costCoreLP_optimum_attained threeClients
  have hv : v ≤ 3 / 2 := pairs_cost ▸ hmin.2 ⟨pairs, pairs_balanced, rfl⟩
  have hsum : (∑ i, x i) ≤ v := hmax.2 ⟨x, hx.noOvercharge, rfl⟩
  have hgrand : threeClients.charFun Set.univ = 2 := by
    simp [threeClients, Set.ncard_univ]
  have := hx.budgetBalance
  rw [hgrand] at this
  linarith

/-! ## Attained optimum at the grand cost with a forced negative share

Two players: `{0}` costs 3, `{1}` costs `-1` and the grand coalition costs 1. The optimum is
`c(N) = 1`, attained only by vectors whose second share is negative. -/

open Classical in
private noncomputable def rebateGame : CoopGame (Fin 2) where
  charFun S := if (1 : Fin 2) ∈ S then (if (0 : Fin 2) ∈ S then 1 else -1)
    else (if (0 : Fin 2) ∈ S then 3 else 0)
  empty := by simp

private def grandOnly (S : Finset (Fin 2)) : ℝ := if S = univ then 1 else 0

private theorem grandOnly_balanced : IsBalancedWeights grandOnly := by
  have h := isBalancedWeights_indicator (B := {(univ : Finset (Fin 2))}) (by decide)
    (fun i => by revert i; decide)
  simp only [Finset.mem_singleton] at h
  exact h

example : ∃ v : ℝ,
    IsGreatest {t | ∃ x : Fin 2 → ℝ, (∀ S : Finset (Fin 2), (∑ i ∈ S, x i) ≤
      rebateGame.charFun ↑S) ∧ t = ∑ i, x i} v ∧
    IsLeast {t | ∃ w : Finset (Fin 2) → ℝ, IsBalancedWeights w ∧
      t = ∑ S, w S * rebateGame.charFun ↑S} v ∧ v = rebateGame.charFun Set.univ := by
  obtain ⟨v, hmax, hmin⟩ := costCoreLP_optimum_attained rebateGame
  have hgrand : rebateGame.charFun Set.univ = 1 := by simp [rebateGame]
  refine ⟨v, hmax, hmin, le_antisymm ?_ ?_⟩
  · refine hmin.2 ⟨grandOnly, grandOnly_balanced, ?_⟩
    simp [grandOnly, Finset.sum_ite_eq']
  · refine hgrand ▸ hmax.2 ⟨![2, -1], fun S => ?_, ?_⟩
    · have hS : ∑ i ∈ S, (![2, -1] : Fin 2 → ℝ) i =
          ∑ i, if i ∈ S then (![2, -1] : Fin 2 → ℝ) i else 0 := by
        rw [sum_ite_mem, univ_inter]
      rw [hS, Fin.sum_univ_two]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
        simp [rebateGame, h0, h1] <;> norm_num
    · simp [Fin.sum_univ_two]
      norm_num

-- No feasible vector, in particular no optimal or full-budget one, is nonnegative.
example (x : Fin 2 → ℝ)
    (hx : ∀ S : Finset (Fin 2), (∑ i ∈ S, x i) ≤ rebateGame.charFun ↑S) : x 1 < 0 := by
  have := hx {1}
  simp [rebateGame] at this
  linarith

/-! ## No players

With no players the only shares are empty and the common optimum is `0`. -/

example (c : CoopGame (Fin 0)) : ∃ v : ℝ,
    IsGreatest {t | ∃ x : Fin 0 → ℝ, (∀ S : Finset (Fin 0), (∑ i ∈ S, x i) ≤ c.charFun ↑S) ∧
      t = ∑ i, x i} v ∧ v = 0 := by
  obtain ⟨v, hmax, -⟩ := costCoreLP_optimum_attained c
  obtain ⟨x, -, hv⟩ := hmax.1
  exact ⟨v, hmax, by simpa using hv⟩
