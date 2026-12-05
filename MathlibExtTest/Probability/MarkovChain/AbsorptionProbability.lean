/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for absorption probabilities of a finite Markov chain

The gambler's ruin on the states `{0, 1, 2}`: `0` and `2` are absorbing, and from `1` the chain
moves to `0` or to `2` with probability `1 / 2` each.

* The chain started at `1` is absorbed at `2` with probability `1 / 2`, the unique solution of
  the first-step equations with the values `0` at `0` and `1` at `2`
  (`Matrix.limUnder_pow_apply_eq_of_harmonic`).
* The chain started at the absorbing state `0` stays there and never reaches `2`
  (`Matrix.pow_apply_of_absorbing`).
* The maximum principle (`Matrix.nonpos_of_harmonic`) bounds every solution of the first-step
  equation at `1` that is nonpositive at the absorbing states, and its version for subharmonic
  functions (`Matrix.nonpos_of_subharmonic`) every function that is at most its one-step mean
  at `1`.
-/

namespace MathlibExtTest.Probability.MarkovChain.AbsorptionProbability

open Filter Matrix

-- The gambler's ruin on `{0, 1, 2}`.
private noncomputable def ruin : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 2, 0, 1 / 2; 0, 0, 1]

private theorem ruin_mem : ruin ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ruin]
  · fin_cases i <;> norm_num [ruin, Fin.sum_univ_three]

-- The states `0` and `2` are absorbing, and `1` reaches `2` in one step.
private theorem ruin_absorbing : ∀ b ∈ ({0, 2} : Set (Fin 3)), ruin b b = 1 := by
  rintro b (rfl | rfl) <;> norm_num [ruin]

private theorem ruin_reach : ∀ x ∉ ({0, 2} : Set (Fin 3)),
    ∃ n, ∃ b ∈ ({0, 2} : Set (Fin 3)), 0 < (ruin ^ n) x b := by
  intro x hx
  have hx1 : x = 1 := by
    fin_cases x <;> simp_all
  subst hx1
  exact ⟨1, 2, by simp, by norm_num [ruin]⟩

-- From `1`, the chain is absorbed at `2` with probability `1 / 2`.
example : (limUnder atTop fun n => (ruin ^ n) 1 2) = 1 / 2 := by
  have h := limUnder_pow_apply_eq_of_harmonic ruin_mem ruin_absorbing ruin_reach (z := 2)
    (by simp) (φ := ![0, 1 / 2, 1]) (fun x hx => ?_) (by simp) (fun b hb hb2 => ?_) 1
  · simpa using h
  · have hx1 : x = 1 := by
      fin_cases x <;> simp_all
    subst hx1
    norm_num [ruin, Fin.sum_univ_three]
  · rcases hb with rfl | rfl
    · simp
    · exact absurd rfl hb2

-- The chain started at the absorbing state `0` stays there and never reaches `2`.
example (n : ℕ) : (ruin ^ n) 0 0 = 1 := by
  simpa using pow_apply_of_absorbing ruin_mem (z := 0) (by norm_num [ruin]) n 0

example (n : ℕ) : (ruin ^ n) 0 2 = 0 := by
  simpa using pow_apply_of_absorbing ruin_mem (z := 0) (by norm_num [ruin]) n 2

-- The maximum principle: a solution of the first-step equation at `1` that is nonpositive at
-- `0` and `2` is nonpositive at `1`.
example (d : Fin 3 → ℝ) (h1 : d 1 = d 0 / 2 + d 2 / 2) (h0 : d 0 ≤ 0) (h2 : d 2 ≤ 0) :
    d 1 ≤ 0 := by
  refine nonpos_of_harmonic ruin_mem ruin_reach (fun x hx => ?_) ?_ 1
  · have hx1 : x = 1 := by
      fin_cases x <;> simp_all
    subst hx1
    rw [h1]
    norm_num [ruin, Fin.sum_univ_three]
    ring
  · rintro b (rfl | rfl)
    · exact h0
    · exact h2

-- The maximum principle for subharmonic functions: a function at most the mean of its neighbours
-- at `1`, and nonpositive at `0` and `2`, is nonpositive at `1`.
example (d : Fin 3 → ℝ) (h1 : d 1 ≤ d 0 / 2 + d 2 / 2) (h0 : d 0 ≤ 0) (h2 : d 2 ≤ 0) :
    d 1 ≤ 0 := by
  refine nonpos_of_subharmonic ruin_mem ruin_reach (fun x hx => ?_) ?_ 1
  · have hx1 : x = 1 := by
      fin_cases x <;> simp_all
    subst hx1
    norm_num [ruin, Fin.sum_univ_three]
    linarith
  · rintro b (rfl | rfl)
    · exact h0
    · exact h2

end MathlibExtTest.Probability.MarkovChain.AbsorptionProbability
