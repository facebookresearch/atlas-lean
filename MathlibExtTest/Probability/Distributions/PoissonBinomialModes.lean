/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonBinomialModes
import Mathlib.Tactic

/-!
# Tests for the sharp mean–mode bounds

At the same boundary mean, some two-trial laws have two modes and others have just one.
The test for three trials checks both endpoints of an interior tie interval.
-/

open Finset ProbabilityTheory ProbabilityTheory.BernoulliModes
noncomputable section

private def uneven : Fin 2 → ℝ := ![1 / 2, 0]
private def even : Fin 2 → ℝ := ![1 / 4, 1 / 4]

private theorem two (p : Fin 2 → ℝ) :
    poissonBinomialPMF p 0 = (1 - p 0) * (1 - p 1) ∧
    poissonBinomialPMF p 1 = p 0 * (1 - p 1) + p 1 * (1 - p 0) ∧
    poissonBinomialPMF p 2 = p 0 * p 1 := by
  let a := p 0
  let b := p 1
  let v : Fin 0 → ℝ := Fin.elim0
  have eq : p = Fin.cons a (Fin.cons b v) := by ext i; fin_cases i <;> rfl
  rw [eq]
  norm_num [poissonBinomialPMF_cons_zero, poissonBinomialPMF_cons_succ,
    show poissonBinomialPMF v 0 = 1 by simp [poissonBinomialPMF],
    poissonBinomialPMF_eq_zero_of_lt v (by decide : 0 < 1),
    poissonBinomialPMF_eq_zero_of_lt v (by decide : 0 < 2)]
  ring

/-- Both profiles have mean $1/2$. Their modal sets differ. -/
example : (∑ i, uneven i) = ∑ i, even i := by norm_num [uneven, even, Fin.sum_univ_two]

/-- The profile with a deterministic failure realizes the boundary tie. -/
example : (∀ k, poissonBinomialPMF uneven k ≤ poissonBinomialPMF uneven 0) ∧
    poissonBinomialPMF uneven 0 = poissonBinomialPMF uneven 1 := by
  obtain ⟨h0,h1,h2⟩ := two uneven
  norm_num [uneven] at h0 h1 h2
  unfold uneven
  refine ⟨fun k ↦ ?_, by rw [h0,h1]⟩
  by_cases hk : k ≤ 2
  · interval_cases k <;> norm_num [h0,h1,h2]
  · rw [poissonBinomialPMF_eq_zero_of_lt _ (by omega),h0]; norm_num

/-- Two equal probabilities at that very same mean give a unique mode instead. -/
example (k : ℕ) (hk : k ≠ 0) : poissonBinomialPMF even k < poissonBinomialPMF even 0 := by
  obtain ⟨h0,h1,h2⟩ := two even
  norm_num [even] at h0 h1 h2
  unfold even
  by_cases h : k ≤ 2
  · interval_cases k <;> norm_num [h0,h1,h2] at *
  · rw [poissonBinomialPMF_eq_zero_of_lt _ (by omega),h0]; norm_num

/-- For three trials, a tie at counts one and two is possible precisely from $4/3$ to $5/3$. -/
example (x : ℝ) : (∃ p : Fin 3 → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧ ∑ i, p i = x ∧
    (∀ j, poissonBinomialPMF p j ≤ poissonBinomialPMF p 1) ∧
    poissonBinomialPMF p 1 = poissonBinomialPMF p 2) ↔ x ∈ Set.Icc (4 / 3) (5 / 3) := by
  convert exists_tied_modes_iff (n := 3) (k := 1) (by decide) x using 2
  norm_num

/-- Heterogeneous positive and deterministic probabilities with integer mean have no tie. -/
example (j : ℕ) (hj : j ≠ 2) :
    poissonBinomialPMF (![1, 1 / 4, 3 / 4] : Fin 3 → ℝ) j <
    poissonBinomialPMF (![1, 1 / 4, 3 / 4] : Fin 3 → ℝ) 2 := by
  apply unique_mode_of_integer_mean _ _ _ hj
  · intro i; fin_cases i <;> norm_num [Set.mem_Icc]
  · norm_num [Fin.sum_univ_succ]
