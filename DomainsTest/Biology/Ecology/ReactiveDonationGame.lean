/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ReactiveDonationGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the repeated donation game

Check both asymmetric marginals and the payoff, first with an unconditional co-player and
then with nonzero product of reactivities. For self-play with `(p, q) = (3/4, 1/2)`, check the
marginals from the product law with probabilities `2/3` and convergence from mutual defection.
-/

namespace DomainsTest.Biology.Ecology

open Filter Matrix Topology
open Domains.Biology.Ecology.ReactiveDonationGame
  Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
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
    apply markovMatrix_mem_rowStochastic_of_mem_Icc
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

private theorem pointMass_step (P Q : Fin 4 → ℝ) (i : Fin 4)
    (hM : markovMatrix P Q ∈ rowStochastic ℝ (Fin 4)) (n : ℕ) :
    let v (t : ℕ) := Pi.single i 1 ᵥ* markovMatrix P Q ^ t
    v (n + 1) 0 + v (n + 1) 1 = v n ⬝ᵥ P ∧
    v (n + 1) 0 + v (n + 1) 2 = v n ⬝ᵥ ![Q 0, Q 2, Q 1, Q 3] ∧
    v n 0 + v n 1 + v n 2 + v n 3 = 1 := by
  intro v
  have hstep : v (n + 1) = v n ᵥ* markovMatrix P Q := by
    simp only [v, pow_succ, vecMul_vecMul]
  have ⟨h₁, h₂⟩ := vecMul_markovMatrix_marginals P Q (v n)
  refine ⟨hstep.symm ▸ h₁, hstep.symm ▸ h₂, ?_⟩
  simpa only [dotProduct_one, Fin.sum_univ_four] using
    vecMul_dotProduct_one_eq_one_rowStochastic (pow_mem hM n)
      (by simp [dotProduct_one, Pi.single_apply])

private theorem tendsto_of_geom_bound {x : ℕ → ℝ} {a r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (h : ∀ n, |x n - a| ≤ r ^ n) : Tendsto x atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
  simpa only [Real.dist_eq] using h n

local notation "B" => (![3 / 4, 0, 3 / 4, 0] : Fin 4 → ℝ)

-- From CD against `(3/4, 0)`, the rates satisfy `x' = 1 - y`, `y' = (3/4)x`.
-- Their errors from `(4/7, 3/7)` contract in one step with a weighted maximum norm.
example :
    let v (t : ℕ) := Pi.single (1 : Fin 4) 1 ᵥ* markovMatrix A B ^ t
    Tendsto (fun t => v t 0 + v t 1) atTop (𝓝 (4 / 7)) ∧
    Tendsto (fun t => v t 0 + v t 2) atTop (𝓝 (3 / 7)) ∧
    Tendsto (fun t => v t ⬝ᵥ ![1, -1, 2, 0]) atTop (𝓝 (2 / 7)) := by
  intro v
  let x (n : ℕ) := v n 0 + v n 1
  let y (n : ℕ) := v n 0 + v n 2
  have hM : markovMatrix A B ∈ rowStochastic ℝ (Fin 4) := by
    apply markovMatrix_mem_rowStochastic_of_mem_Icc <;>
      intro i <;> fin_cases i <;> norm_num [Set.mem_Icc]
  have step (n : ℕ) : x (n + 1) = 1 - y n ∧ y (n + 1) = (3 / 4) * x n := by
    obtain ⟨h₁, h₂, hsum⟩ := pointMass_step A B 1 hM n
    change x (n + 1) = _ at h₁
    change y (n + 1) = _ at h₂
    change v n 0 + v n 1 + v n 2 + v n 3 = 1 at hsum
    norm_num [-single_vecMul, dotProduct, Fin.sum_univ_four] at h₁ h₂
    constructor <;> dsimp only [x, y] at * <;> linarith
  have hpos : 0 ≤ (7 / 8 : ℝ) := by norm_num
  have hlt : (7 / 8 : ℝ) < 1 := by norm_num
  have bound (n : ℕ) : |x n - 4 / 7| ≤ (7 / 8 : ℝ) ^ n ∧
      |y n - 3 / 7| ≤ (7 / 8 : ℝ) ^ (n + 1) := by
    induction n with
    | zero => norm_num [x, y, v, Pi.single_apply]
    | succ n ih =>
      obtain ⟨hx, hy⟩ := step n
      constructor
      · rw [hx, show 1 - y n - 4 / 7 = -(y n - 3 / 7) by ring, abs_neg]
        exact ih.2
      · calc
          |y (n + 1) - 3 / 7| = (3 / 4) * |x n - 4 / 7| := by
            rw [hy, show (3 / 4) * x n - 3 / 7 = (3 / 4) * (x n - 4 / 7) by ring,
              abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3 / 4 : ℝ))]
          _ ≤ (3 / 4) * (7 / 8 : ℝ) ^ n := mul_le_mul_of_nonneg_left ih.1 (by norm_num)
          _ ≤ (7 / 8 : ℝ) ^ (n + 1 + 1) := by
            rw [Nat.add_assoc, pow_add, mul_comm (3 / 4 : ℝ)]
            exact mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg hpos _)
  have hx := tendsto_of_geom_bound hpos hlt fun n => (bound n).1
  have hy := tendsto_of_geom_bound hpos hlt fun n => (bound n).2.trans (by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hpos _) hlt.le)
  refine ⟨hx, hy, ?_⟩
  have payoff (n : ℕ) : v n ⬝ᵥ ![1, -1, 2, 0] = 2 * y n - x n := by
    norm_num [dotProduct, Fin.sum_univ_four, x, y]
    ring
  have hp : Tendsto (fun n => 2 * y n - x n) atTop (𝓝 ((2 : ℝ) * (3 / 7) - 4 / 7)) :=
    (hy.const_mul (2 : ℝ)).sub hx
  rw [show (2 : ℝ) * (3 / 7) - 4 / 7 = 2 / 7 by norm_num] at hp
  exact hp.congr fun n => (payoff n).symm

-- From DD, the two marginals rise from zero as `2/3 - (2/3)(1/4)^n`.
example :
    let v (t : ℕ) := Pi.single (3 : Fin 4) 1 ᵥ* markovMatrix S S ^ t
    Tendsto (fun t => v t 0 + v t 1) atTop (𝓝 (2 / 3)) ∧
    Tendsto (fun t => v t 0 + v t 2) atTop (𝓝 (2 / 3)) := by
  intro v
  let x (n : ℕ) := v n 0 + v n 1
  let y (n : ℕ) := v n 0 + v n 2
  let z (n : ℕ) : ℝ := 2 / 3 - (2 / 3) * (1 / 4) ^ n
  have hM : markovMatrix S S ∈ rowStochastic ℝ (Fin 4) := by
    apply markovMatrix_mem_rowStochastic_of_mem_Icc <;>
      intro i <;> fin_cases i <;> norm_num [Set.mem_Icc]
  have step (n : ℕ) : x (n + 1) = 1 / 2 + y n / 4 ∧ y (n + 1) = 1 / 2 + x n / 4 := by
    obtain ⟨h₁, h₂, hsum⟩ := pointMass_step S S 3 hM n
    change x (n + 1) = _ at h₁
    change y (n + 1) = _ at h₂
    change v n 0 + v n 1 + v n 2 + v n 3 = 1 at hsum
    norm_num [-single_vecMul, dotProduct, Fin.sum_univ_four] at h₁ h₂
    constructor <;> dsimp only [x, y] at * <;> linarith
  have formula (n : ℕ) : x n = z n ∧ y n = z n := by
    induction n with
    | zero => norm_num [x, y, z, v, Pi.single_apply]
    | succ n ih =>
      rw [(step n).1, (step n).2, ih.1, ih.2]
      dsimp only [z]
      rw [pow_succ]
      constructor <;> ring
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hz : Tendsto z atTop (𝓝 (2 / 3)) := by
    simpa only [mul_zero, sub_zero] using (hgeom.const_mul (2 / 3 : ℝ)).const_sub (2 / 3 : ℝ)
  exact ⟨hz.congr fun n => (formula n).1.symm, hz.congr fun n => (formula n).2.symm⟩

private def zeroProb : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num [Set.mem_Icc]⟩
private def oneProb : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num [Set.mem_Icc]⟩
private noncomputable def threeQuarters : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num [Set.mem_Icc]⟩

-- The public theorem must return the independently computed asymmetric limits.
example :
    let v (t : ℕ) := Pi.single (1 : Fin 4) 1 ᵥ* markovMatrix A B ^ t
    Tendsto (fun t => v t 0 + v t 1) atTop (𝓝 (4 / 7)) ∧
    Tendsto (fun t => v t 0 + v t 2) atTop (𝓝 (3 / 7)) ∧
    Tendsto (fun t => v t ⬝ᵥ ![1, -1, 2, 0]) atTop (𝓝 (2 / 7)) := by
  have h := tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one
    zeroProb oneProb threeQuarters zeroProb
    (b := 2) (c := 1) (by norm_num) (by norm_num) (by norm_num [zeroProb, oneProb, threeQuarters])
  have hlim := h.1 (Convexity.StdSimplex.single (R := ℝ) (1 : Fin 4))
  norm_num [zeroProb, oneProb, threeQuarters, Convexity.StdSimplex.weights_single,
    Finsupp.single_eq_pi_single] at hlim ⊢
  exact hlim

end DomainsTest.Biology.Ecology
