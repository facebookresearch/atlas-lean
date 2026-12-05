/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AbsorptionComparison
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the comparison of superharmonic functions with absorption probabilities

The gambler's ruin on the states `{0, 1, 2}`: `0` and `2` are absorbing, and from `1` the chain
moves to `0` or to `2` with probability `1 / 2` each.

* Absorption in `{0, 2}` is certain from `1` (`Matrix.sum_limUnder_pow_apply_eq_one`).
* The function `(0, 3 / 4, 1)` is superharmonic at `1`, so the probability of absorption at `2`
  from `1` is at most `3 / 4`; the function `(0, 1 / 4, 1)` is subharmonic at `1`, so it is at
  least `1 / 4`.
* The constant `1` is a nonnegative superharmonic function, which bounds the probability of
  absorption at `2` by `1` without any reachability hypothesis
  (`Matrix.sum_limUnder_pow_apply_mul_le_of_nonneg`).
-/

namespace MathlibExtTest.Probability.MarkovChain.AbsorptionComparison

open Filter Finset Matrix

-- The gambler's ruin on `{0, 1, 2}`.
private noncomputable def ruinChain : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 2, 0, 1 / 2; 0, 0, 1]

private theorem ruinChain_mem : ruinChain ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ruinChain]
  · fin_cases i <;> norm_num [ruinChain, Fin.sum_univ_three]

private theorem ruinChain_absorbing : ∀ b ∈ ({0, 2} : Finset (Fin 3)), ruinChain b b = 1 := by
  intro b hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl <;> norm_num [ruinChain]

private theorem ruinChain_reach : ∀ x ∉ ({0, 2} : Finset (Fin 3)),
    ∃ n, ∃ b ∈ ({0, 2} : Finset (Fin 3)), 0 < (ruinChain ^ n) x b := by
  intro x hx
  have hx1 : x = 1 := by
    fin_cases x <;> simp_all
  subst hx1
  exact ⟨1, 2, by simp, by norm_num [ruinChain]⟩

-- The only state outside `{0, 2}` is `1`.
private theorem eq_one_of_not_mem {x : Fin 3} (hx : x ∉ ({0, 2} : Finset (Fin 3))) : x = 1 := by
  fin_cases x <;> simp_all

-- Absorption in `{0, 2}` is certain.
example : ∑ b ∈ ({0, 2} : Finset (Fin 3)), (limUnder atTop fun n => (ruinChain ^ n) 1 b) = 1 :=
  sum_limUnder_pow_apply_eq_one ruinChain_mem ruinChain_absorbing ruinChain_reach 1

-- A superharmonic function bounds the probability of absorption at `2` from `1` by `3 / 4`.
example : (limUnder atTop fun n => (ruinChain ^ n) 1 2) ≤ 3 / 4 := by
  have h := sum_limUnder_pow_apply_mul_le_of_superharmonic ruinChain_mem ruinChain_absorbing
    ruinChain_reach (u := ![0, 3 / 4, 1]) (fun x hx => by
      rw [eq_one_of_not_mem hx]
      norm_num [ruinChain, Fin.sum_univ_three]) 1
  rw [sum_pair (by decide)] at h
  simpa using h

-- A subharmonic function bounds it from below by `1 / 4`.
example : 1 / 4 ≤ (limUnder atTop fun n => (ruinChain ^ n) 1 2) := by
  have h := le_sum_limUnder_pow_apply_mul_of_subharmonic ruinChain_mem ruinChain_absorbing
    ruinChain_reach (u := ![0, 1 / 4, 1]) (fun x hx => by
      rw [eq_one_of_not_mem hx]
      norm_num [ruinChain, Fin.sum_univ_three]) 1
  rw [sum_pair (by decide)] at h
  simpa using h

-- The constant `1` bounds the probability of absorption at `2` by `1`, with no reachability
-- hypothesis.
example (x : Fin 3) : (limUnder atTop fun n => (ruinChain ^ n) x 2) ≤ 1 := by
  have h := sum_limUnder_pow_apply_mul_le_of_nonneg ruinChain_mem (B := {2})
    (fun b hb => by simp only [mem_singleton] at hb; subst hb; norm_num [ruinChain])
    (u := fun _ => 1) (fun _ => zero_le_one) (fun y _ => by
      simp [sum_row_of_mem_rowStochastic ruinChain_mem y]) x
  simpa using h

end MathlibExtTest.Probability.MarkovChain.AbsorptionComparison
