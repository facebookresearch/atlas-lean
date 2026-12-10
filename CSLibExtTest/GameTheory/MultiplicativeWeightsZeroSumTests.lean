/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.MultiplicativeWeightsZeroSum
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for multiplicative weights in zero-sum games

* Runs of multiplicative weights exist from every start (`run`), so the theorem applies to them.
* Matching pennies, with payoffs in `[0, 1]` and the uniform equilibrium: one explicit step from
  `((2/3, 1/3), (1/2, 1/2))`, which is not an equilibrium, so the divergence from the
  equilibrium never decreases and the smallest coordinate tends to zero; and from the uniform
  starts the time averages are `ε_T`-approximate equilibria with `ε_T = 2 log 2 / (η T) + η / 4`.
* Zero-sum matching pennies, with payoffs `±1`: from the uniform starts the time averages are
  `ε_T`-approximate equilibria with `ε_T = 2 log 2 / (η T) + η`.
* Rock–paper–scissors, with payoffs in `[0, 1]` and the uniform equilibrium: from
  `((1/2, 1/4, 1/4), (1/3, 1/3, 1/3))` the divergence never decreases and the smallest coordinate
  tends to zero.
-/

namespace CSLibExtTest.GameTheory.MultiplicativeWeightsZeroSum

open Cslib.GameTheory.MultiplicativeWeightsZeroSum MathlibExt.GameTheory.LemkeHowsonWanted
open MathlibExt.GameTheory MathlibExt.Probability.LearningTheory.NoRegretEquilibrium
open Finset Filter Convexity
open scoped Topology

variable {m n : ℕ}

/-! ### Runs exist -/

private theorem sum_mul_exp_pos {d : ℕ} (p : StdSimplex ℝ (Fin d)) (g : Fin d → ℝ) :
    0 < ∑ k, p.weights k * Real.exp (g k) := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < p.weights k := by
    by_contra h
    push Not at h
    have : ∑ k, p.weights k ≤ 0 := sum_nonpos fun k _ => h k
    rw [p.total_of_fintype] at this
    norm_num at this
  exact lt_of_lt_of_le (mul_pos hk (Real.exp_pos _))
    (single_le_sum (fun j _ => mul_nonneg (p.nonneg j) (Real.exp_pos _).le) (mem_univ k))

-- Exponential reweighting of a mixed strategy.
private noncomputable def reweight {d : ℕ} (p : StdSimplex ℝ (Fin d)) (g : Fin d → ℝ) :
    StdSimplex ℝ (Fin d) :=
  StdSimplex.ofWeights (fun i => p.weights i * Real.exp (g i) / ∑ k, p.weights k * Real.exp (g k))
    (fun i => div_nonneg (mul_nonneg (p.nonneg i) (Real.exp_pos _).le)
      (sum_mul_exp_pos p g).le)
    (by rw [← sum_div, div_self (sum_mul_exp_pos p g).ne'])

-- Simultaneous multiplicative weights from `(x₀, y₀)`.
private noncomputable def run (A B : Fin m → Fin n → ℝ) (η : ℝ) (x₀ : StdSimplex ℝ (Fin m))
    (y₀ : StdSimplex ℝ (Fin n)) : ℕ → StdSimplex ℝ (Fin m) × StdSimplex ℝ (Fin n)
  | 0 => (x₀, y₀)
  | t + 1 =>
    (reweight (run A B η x₀ y₀ t).1 fun i => η * ∑ j, A i j * (run A B η x₀ y₀ t).2.weights j,
      reweight (run A B η x₀ y₀ t).2 fun j => η * ∑ i, (run A B η x₀ y₀ t).1.weights i * B i j)

private theorem run_x (A B : Fin m → Fin n → ℝ) (η : ℝ) (x₀ : StdSimplex ℝ (Fin m))
    (y₀ : StdSimplex ℝ (Fin n)) (t : ℕ) (i : Fin m) :
    (run A B η x₀ y₀ (t + 1)).1.weights i = (run A B η x₀ y₀ t).1.weights i *
      Real.exp (η * ∑ j, A i j * (run A B η x₀ y₀ t).2.weights j) /
        ∑ k, (run A B η x₀ y₀ t).1.weights k *
          Real.exp (η * ∑ j, A k j * (run A B η x₀ y₀ t).2.weights j) := by
  simp [run, reweight]

private theorem run_y (A B : Fin m → Fin n → ℝ) (η : ℝ) (x₀ : StdSimplex ℝ (Fin m))
    (y₀ : StdSimplex ℝ (Fin n)) (t : ℕ) (j : Fin n) :
    (run A B η x₀ y₀ (t + 1)).2.weights j = (run A B η x₀ y₀ t).2.weights j *
      Real.exp (η * ∑ i, (run A B η x₀ y₀ t).1.weights i * B i j) /
        ∑ k, (run A B η x₀ y₀ t).2.weights k *
          Real.exp (η * ∑ i, (run A B η x₀ y₀ t).1.weights i * B i k) := by
  simp [run, reweight]

/-! ### Matching pennies -/

-- The row player wins `1` when the coins match; the column player wins `1 - A`.
private def penA (i j : Fin 2) : ℝ := if i = j then 1 else 0

private def penB (i j : Fin 2) : ℝ := 1 - penA i j

private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)

private noncomputable def twoThirds : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![2 / 3, 1 / 3] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

private theorem pen_nash : IsBimatrixNash penA penB half half := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> simp [bilinPayoff, half, penA, Finsupp.single_apply]
  · fin_cases j <;> simp [bilinPayoff, half, penA, penB, Finsupp.single_apply] <;> norm_num

-- `((2/3, 1/3), (1/2, 1/2))` is not an equilibrium: the column player gains by switching.
private theorem pen_not_nash : ¬ IsBimatrixNash penA penB twoThirds half := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  rintro ⟨-, h⟩
  have := h 1
  simp [bilinPayoff, half, twoThirds, penA, penB, Fin.sum_univ_two, Finsupp.single_apply] at this
  norm_num at this

-- One explicit step: the row player keeps `(2/3, 1/3)`, as both rows earn `1/2`, and the column
-- player moves towards the column that `x` matches less.
example (η : ℝ) :
    (run penA penB η twoThirds half 1).1.weights 0 = 2 / 3 ∧
      (run penA penB η twoThirds half 1).2.weights 1 =
        Real.exp (2 * η / 3) / (Real.exp (η / 3) + Real.exp (2 * η / 3)) := by
  constructor
  · rw [run_x]
    simp [run, half, twoThirds, penA, Fin.sum_univ_two]
    field_simp
    norm_num
  · rw [run_y]
    simp [run, half, twoThirds, penA, penB, Fin.sum_univ_two]
    rw [show η * (2 / 3) = 2 * η / 3 by ring, show η * 3⁻¹ = η / 3 by ring, ← mul_add,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]

-- From `((2/3, 1/3), (1/2, 1/2))`, the divergence never decreases and the smallest coordinate
-- tends to zero.
example {η : ℝ} (hη : 0 < η) :
    Monotone (fun t => ∑ i, half.weights i *
        Real.log (half.weights i / (run penA penB η twoThirds half t).1.weights i) +
      ∑ j, half.weights j *
        Real.log (half.weights j / (run penA penB η twoThirds half t).2.weights j)) ∧
    Tendsto (fun t => min (⨅ i, (run penA penB η twoThirds half t).1.weights i)
      (⨅ j, (run penA penB η twoThirds half t).2.weights j)) atTop (𝓝 0) := by
  have h := multiplicativeWeights_diverge_zeroSum penA penB 1 (fun i j => by simp [penB])
    half half pen_nash (fun i => by simp [half]) (fun j => by simp [half]) hη
    (fun t => (run penA penB η twoThirds half t).1) (fun t => (run penA penB η twoThirds half t).2)
    (fun i => by fin_cases i <;> simp [run, twoThirds]) (fun j => by simp [run, half])
    (run_x penA penB η twoThirds half) (run_y penA penB η twoThirds half)
  exact ⟨h.1, (h.2.1 pen_not_nash).1⟩

-- From the uniform starts, the time averages of `T ≥ 1` rounds form an additive
-- `ε_T`-approximate equilibrium with `ε_T = 2 log 2 / (η T) + η / 4`.
example {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T) :
    IsAdditiveApproxBimatrixNash (2 * Real.log 2 / (η * T) + η / 4) penA penB
      (avgStrategy hT fun t => (run penA penB η half half t).1)
      (avgStrategy hT fun t => (run penA penB η half half t).2) := by
  have h := multiplicativeWeights_diverge_zeroSum penA penB 1 (fun i j => by simp [penB])
    half half pen_nash (fun i => by simp [half]) (fun j => by simp [half]) hη
    (fun t => (run penA penB η half half t).1) (fun t => (run penA penB η half half t).2)
    (fun i => by simp [run, half]) (fun j => by simp [run, half])
    (run_x penA penB η half half) (run_y penA penB η half half)
  have h01 : ∀ i j, 0 ≤ penA i j ∧ penA i j ≤ 1 := fun i j => by
    unfold penA; split_ifs <;> norm_num
  have hb := ((h.2.2.1 0 1 one_pos h01).2.1 T hT).1
  have hu := h.2.2.2 (fun i => by simp [run, half]) (fun j => by simp [run, half])
  simp only [hu.1, hu.2] at hb
  convert hb using 2 <;> push_cast <;> ring

/-! ### Zero-sum matching pennies -/

-- The row player wins `1` when the coins match and loses `1` otherwise.
private def zpenA (i j : Fin 2) : ℝ := if i = j then 1 else -1

private def zpenB (i j : Fin 2) : ℝ := -zpenA i j

private theorem zpen_nash : IsBimatrixNash zpenA zpenB half half := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> simp [bilinPayoff, half, zpenA, Finsupp.single_apply, Fin.sum_univ_two]
  · fin_cases j <;> simp [bilinPayoff, half, zpenA, zpenB, Finsupp.single_apply, Fin.sum_univ_two]

-- With payoffs in `[-1, 1]`, from the uniform starts the time averages of `T ≥ 1` rounds form an
-- additive `ε_T`-approximate equilibrium with `ε_T = 2 log 2 / (η T) + η`.
example {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T) :
    IsAdditiveApproxBimatrixNash (2 * Real.log 2 / (η * T) + η) zpenA zpenB
      (avgStrategy hT fun t => (run zpenA zpenB η half half t).1)
      (avgStrategy hT fun t => (run zpenA zpenB η half half t).2) := by
  have h := multiplicativeWeights_diverge_zeroSum zpenA zpenB 0 (fun i j => by simp [zpenB])
    half half zpen_nash (fun i => by simp [half]) (fun j => by simp [half]) hη
    (fun t => (run zpenA zpenB η half half t).1) (fun t => (run zpenA zpenB η half half t).2)
    (fun i => by simp [run, half]) (fun j => by simp [run, half])
    (run_x zpenA zpenB η half half) (run_y zpenA zpenB η half half)
  have hab : ∀ i j, -1 ≤ zpenA i j ∧ zpenA i j ≤ 1 := fun i j => by
    unfold zpenA; split_ifs <;> norm_num
  have hb := ((h.2.2.1 (-1) 1 (by norm_num) hab).2.1 T hT).1
  have hu := h.2.2.2 (fun i => by simp [run, half]) (fun j => by simp [run, half])
  simp only [hu.1, hu.2] at hb
  convert hb using 2 <;> push_cast <;> ring

/-! ### Rock–paper–scissors -/

-- The row player wins `1` against the action it beats, `1/2` on a tie and `0` otherwise.
private noncomputable def rpsA (i j : Fin 3) : ℝ :=
  if i = j then 1 / 2 else if j = i + 1 then 0 else 1

private noncomputable def rpsB (i j : Fin 3) : ℝ := 1 - rpsA i j

private noncomputable def third : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights (fun _ => 1 / 3) (fun _ => by norm_num) (by norm_num)

private noncomputable def start : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![1 / 2, 1 / 4, 1 / 4] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

private theorem rps_nash : IsBimatrixNash rpsA rpsB third third := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> simp [bilinPayoff, third, rpsA, Fin.sum_univ_three, Finsupp.single_apply] <;>
      norm_num
  · fin_cases j <;>
      simp [bilinPayoff, third, rpsA, rpsB, Fin.sum_univ_three, Finsupp.single_apply] <;>
      norm_num

-- `((1/2, 1/4, 1/4), (1/3, 1/3, 1/3))` is not an equilibrium: the column player gains by
-- switching to the action that beats the row player's favourite.
private theorem rps_not_nash : ¬ IsBimatrixNash rpsA rpsB start third := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  rintro ⟨-, h⟩
  have := h 1
  simp [bilinPayoff, third, start, rpsA, rpsB, Fin.sum_univ_three, Finsupp.single_apply] at this
  norm_num at this

example {η : ℝ} (hη : 0 < η) :
    Monotone (fun t => ∑ i, third.weights i *
        Real.log (third.weights i / (run rpsA rpsB η start third t).1.weights i) +
      ∑ j, third.weights j *
        Real.log (third.weights j / (run rpsA rpsB η start third t).2.weights j)) ∧
    Tendsto (fun t => min (⨅ i, (run rpsA rpsB η start third t).1.weights i)
      (⨅ j, (run rpsA rpsB η start third t).2.weights j)) atTop (𝓝 0) := by
  have h := multiplicativeWeights_diverge_zeroSum rpsA rpsB 1 (fun i j => by simp [rpsB])
    third third rps_nash (fun i => by simp [third]) (fun j => by simp [third]) hη
    (fun t => (run rpsA rpsB η start third t).1) (fun t => (run rpsA rpsB η start third t).2)
    (fun i => by fin_cases i <;> simp [run, start]) (fun j => by simp [run, third])
    (run_x rpsA rpsB η start third) (run_y rpsA rpsB η start third)
  exact ⟨h.1, (h.2.1 rps_not_nash).1⟩

end CSLibExtTest.GameTheory.MultiplicativeWeightsZeroSum
