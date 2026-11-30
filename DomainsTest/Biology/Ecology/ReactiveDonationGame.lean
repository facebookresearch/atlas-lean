/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ReactiveDonationGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the repeated donation game

Compute the asymmetric marginals and payoff when player 1 does the opposite of player 2's
previous action and player 2 cooperates unconditionally with probability `1/4`. In self-play
with `(p, q) = (3/4, 1/2)`, check the marginals from the product law with probabilities `2/3`.
-/

namespace DomainsTest.Biology.Ecology

open Domains.Biology.Ecology Filter Matrix Topology
  WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

local notation "A" => (![0, 1, 0, 1] : Fin 4 → ℝ)
local notation "U" => (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ)
local notation "S" => (![3 / 4, 1 / 2, 3 / 4, 1 / 2] : Fin 4 → ℝ)

-- From CD player 1 cooperates next, but from DC player 1 defects next.
example :
    let v (i : Fin 4) := Pi.single i 1 ᵥ* markovMatrix A U
    v 1 0 + v 1 1 = 1 ∧ v 2 0 + v 2 1 = 0 := by
  dsimp only
  constructor
  · simpa [dotProduct, Fin.sum_univ_four, Pi.single_apply] using
      (vecMul_markovMatrix_marginals A U (Pi.single 1 1)).1
  · simpa [dotProduct, Fin.sum_univ_four, Pi.single_apply] using
      (vecMul_markovMatrix_marginals A U (Pi.single 2 1)).1

-- From round two onwards, the rates are `3/4` and `1/4`, from any normalized start.
-- With b = 2 and c = 1 the expected payoff is `2 * (1/4) - 3/4 = -1/4`.
example (v₀ : Fin 4 → ℝ) (hv₀ : ∑ i, v₀ i = 1) (t : ℕ) :
    let v := v₀ ᵥ* markovMatrix A U ^ (t + 2)
    v 0 + v 1 = 3 / 4 ∧ v 0 + v 2 = 1 / 4 ∧ v ⬝ᵥ ![1, -1, 2, 0] = -1 / 4 := by
  intro v
  let M := markovMatrix A U
  have hM : M ∈ rowStochastic ℝ (Fin 4) := by
    apply markovMatrix_mem_rowStochastic
    · intro i
      fin_cases i <;> norm_num [Set.mem_Icc]
    · intro i
      fin_cases i <;> norm_num [Set.mem_Icc]
  let w (n : ℕ) := v₀ ᵥ* M ^ n
  have hsum (n : ℕ) : w n 0 + w n 1 + w n 2 + w n 3 = 1 := by
    simpa only [dotProduct_one, Fin.sum_univ_four] using
      vecMul_dotProduct_one_eq_one_rowStochastic (pow_mem hM n) (by rwa [dotProduct_one])
  have step (n : ℕ) : w (n + 1) 0 + w (n + 1) 1 = w n 1 + w n 3 ∧
      w (n + 1) 0 + w (n + 1) 2 = 1 / 4 := by
    have h := vecMul_markovMatrix_marginals A U (w n)
    change (w n ᵥ* M) 0 + (w n ᵥ* M) 1 = _ ∧ (w n ᵥ* M) 0 + (w n ᵥ* M) 2 = _ at h
    have hsucc : w (n + 1) = w n ᵥ* M := by simp only [w, pow_succ, vecMul_vecMul]
    rw [hsucc]
    norm_num [dotProduct, Fin.sum_univ_four] at h
    exact ⟨h.1, by linarith [h.2, hsum n]⟩
  have h₁ : v 0 + v 1 = 3 / 4 := by
    change w (t + 1 + 1) 0 + w (t + 1 + 1) 1 = _
    rw [(step (t + 1)).1]
    linarith [(step t).2, hsum (t + 1)]
  have h₂ : v 0 + v 2 = 1 / 4 := (step (t + 1)).2
  refine ⟨h₁, h₂, ?_⟩
  norm_num [dotProduct, Fin.sum_univ_four]
  linarith

-- The two marginals are already `2/3` at the next step from the independent product law.
example :
    let v := (![4 / 9, 2 / 9, 2 / 9, 1 / 9] : Fin 4 → ℝ) ᵥ* markovMatrix S S
    v 0 + v 1 = 2 / 3 ∧ v 0 + v 2 = 2 / 3 := by
  intro v
  have h := vecMul_markovMatrix_marginals S S ![4 / 9, 2 / 9, 2 / 9, 1 / 9]
  change v 0 + v 1 = _ ∧ v 0 + v 2 = _ at h
  norm_num [dotProduct, Fin.sum_univ_four] at h
  constructor <;> linarith [h.1, h.2]

private def zeroProb : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num [Set.mem_Icc]⟩
private def oneProb : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num [Set.mem_Icc]⟩
private noncomputable def quarter : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num [Set.mem_Icc]⟩

-- A client gets the limiting payoff starting from DC, using the public theorem.
example :
    Tendsto (fun t : ℕ => (Pi.single 2 1 ᵥ* markovMatrix A U ^ t) ⬝ᵥ ![1, -1, 2, 0])
      atTop (𝓝 (-1 / 4 : ℝ)) := by
  have h := tendsto_reactive_cooperation_and_payoff zeroProb oneProb quarter quarter
    (b := 2) (c := 1) (by norm_num) (by norm_num) (by simp)
  have hpay := (h.1 (Convexity.StdSimplex.single (R := ℝ) (2 : Fin 4))).2.2
  norm_num [zeroProb, oneProb, quarter, Convexity.StdSimplex.weights_single,
    Finsupp.single_eq_pi_single] at hpay ⊢
  exact hpay

end DomainsTest.Biology.Ecology
