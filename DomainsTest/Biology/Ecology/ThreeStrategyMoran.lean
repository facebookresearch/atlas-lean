/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ThreeStrategyMoran
import Mathlib.Tactic.NormNum

/-!
# Tests for the three-strategy Moran process

* The probability `Z⁺` that the number of A individuals grows, at an explicit state.
* Pay-off fitnesses: neutral selection `w = 0` gives fitness `1`, constant pay-off rows with
  `w = 1` give constant fitnesses for every `N ≥ 2` (so the constant-fitness hypothesis of
  `fixationProb_coupling_bounds` is satisfiable), and positive pay-offs give positive fitnesses.
* The constant-fitness bound `3 / 5 ≤ α` at the state `(1, 1)` of a population of two with
  fitnesses `3 > 2 > 1`.
* The monomorphic state of type A fixes A, and A never fixes once it is absent.
-/

namespace DomainsTest.Biology.Ecology.ThreeStrategyMoran

open Domains.Biology.Ecology.ThreeStrategyMoran

-- At the state `(1, 1)` of a population of two with fitnesses `2, 1, 1`, A grows with
-- probability `(1 · 2 / 3) (1 / 2) = 1 / 3`.
example : upProb (constFitness ![2, 1, 1]) 2 0 ![1, 1, 0] = 1 / 3 := by
  have : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  simp only [upProb, this, replaceProb, totalFitness, constFitness, Fin.sum_univ_three]
  rw [Finset.sum_pair (by decide)]
  norm_num

-- Neutral selection: every fitness is `1`.
example (M : Matrix (Fin 3) (Fin 3) ℝ) (N : ℕ) (k : Fin 3) (x : Fin 3 → ℕ) :
    payoffFitness M 0 N k x = 1 := by
  simp [payoffFitness]

-- Constant pay-off rows with `w = 1` give the constant fitnesses, for every `N ≥ 2`.
example (c : Fin 3 → ℝ) {N : ℕ} (hN : 2 ≤ N) (k : Fin 3) (x : State N) :
    payoffFitness (fun k _ => c k) 1 N k x = c k := by
  have hsum : ∑ l, ((x.1 l : ℝ) - if l = k then 1 else 0) = N - 1 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, x.2]
    simp
  have hN' : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [payoffFitness, ← Finset.mul_sum, hsum]
  field_simp
  ring

-- Positive pay-offs and `w = 1 / 2` give positive fitnesses.
example (N : ℕ) : PositiveFitness (payoffFitness (fun _ _ => 1) (1 / 2) N) N :=
  positiveFitness_payoff (fun _ _ => one_pos) (by norm_num) (by norm_num)

-- With fitnesses `3 > 2 > 1`, A fixes from `(1, 1)` in a population of two with probability at
-- least `(1 - (3/2)⁻¹) / (1 - (3/2)⁻²) = 3 / 5`.
example : (3 : ℝ) / 5 ≤ fixationProb (constFitness ![3, 2, 1]) 2 0 ⟨![1, 1, 0], by decide⟩ := by
  have h := (fixationProb_bounds_const (f := 3) (g := 2) (h := 1) (by norm_num) (by norm_num)
    (by norm_num) (N := 2) (by norm_num) ⟨![1, 1, 0], by decide⟩).1.1
  norm_num at h
  exact h

-- The monomorphic state of type A fixes A, and A never fixes from a state without A.
example : fixationProb (constFitness ![3, 2, 1]) 2 0 (vertex 2 0) = 1 :=
  fixationProb_vertex_self (positiveFitness_const (by intro k; fin_cases k <;> norm_num)) 0

example : fixationProb (constFitness ![3, 2, 1]) 2 0 ⟨![0, 1, 1], by decide⟩ = 0 :=
  fixationProb_of_absent (by norm_num) rfl

end DomainsTest.Biology.Ecology.ThreeStrategyMoran
