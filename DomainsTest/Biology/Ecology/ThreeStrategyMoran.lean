/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ThreeStrategyMoran
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the three-strategy Moran process

* The probability `Z⁺` that the number of A individuals grows, at an explicit state.
* Pay-off fitnesses: neutral selection `w = 0` gives fitness `1`, constant pay-off rows with
  `w = 1` give constant fitnesses for every `N ≥ 2` (so the constant-fitness hypothesis of
  `fixationProb_coupling_bounds` is satisfiable), and positive pay-offs give positive fitnesses.
* The constant-fitness bound `3 / 5 ≤ α` at the state `(1, 1)` of a population of two with
  fitnesses `3 > 2 > 1`, from `fixationProb_bounds_const` and from the stating theorem
  `fixationProb_coupling_bounds` for the pay-off rows `3, 2, 1` and `w = 1`.
* The stating theorem's comparison-chain clauses for that pay-off model: the comparison chains
  have no steps from the endpoints, and `π^low ≤ α ≤ π^up`.
* The monomorphic state of type A fixes A, and A never fixes once it is absent.
-/

namespace DomainsTest.Biology.Ecology.ThreeStrategyMoran

open Domains.Biology.Ecology.ThreeStrategyMoran MathlibExt.Probability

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

-- The pay-off model with constant rows `3, 2, 1` and `w = 1`.
private theorem const_rows_pos :
    ∀ k l : Fin 3, 0 < (fun k (_ : Fin 3) => (![3, 2, 1] : Fin 3 → ℝ) k) k l := by
  intro k l; fin_cases k <;> norm_num

private theorem const_rows_two (c : Fin 3 → ℝ) (x : State 2) (k : Fin 3) :
    payoffFitness (fun k _ => c k) 1 2 k x = c k := by
  have hsum : ∑ l, ((x.1 l : ℝ) - if l = k then 1 else 0) = 2 - 1 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, x.2]
    simp
  simp only [payoffFitness, ← Finset.mul_sum, hsum]
  norm_num

-- The stating theorem applied to the pay-off rows `3, 2, 1` with `w = 1`, where the fitnesses
-- are the constants `3 > 2 > 1`: A fixes from `(1, 1)` with probability at least `3 / 5`.
example : (3 : ℝ) / 5 ≤
    fixationProb (payoffFitness (fun k _ => (![3, 2, 1] : Fin 3 → ℝ) k) 1 2) 2 0
      ⟨![1, 1, 0], by decide⟩ := by
  have h := ((fixationProb_coupling_bounds const_rows_pos (w := 1) (by norm_num) le_rfl).2.2 3 2 1
    (by norm_num) (by norm_num) (by norm_num)).1 2 (by norm_num)
    (fun x => ⟨const_rows_two _ x 0, const_rows_two _ x 1, const_rows_two _ x 2⟩)
    ⟨![1, 1, 0], by decide⟩
  have h1 := h.1.1
  norm_num at h1
  exact h1

-- The stating theorem's comparison-chain clauses for the same model: the lower comparison chain
-- has no up-step from `0`, and `π^low ≤ α ≤ π^up` at every state.
example : lowUp (payoffFitness (fun k _ => (![3, 2, 1] : Fin 3 → ℝ) k) 1 2) 2 0 0 = 0 :=
  (((fixationProb_coupling_bounds const_rows_pos (w := 1) (by norm_num) le_rfl).2.1 2
    (by norm_num) 0).2.2.1 0 (Or.inl rfl)).1

example (x : State 2) :
    BirthDeathChain.fixationProb
        (lowUp (payoffFitness (fun k _ => (![3, 2, 1] : Fin 3 → ℝ) k) 1 2) 2 0)
        (lowDown (payoffFitness (fun k _ => (![3, 2, 1] : Fin 3 → ℝ) k) 1 2) 2 0) 2 (x.1 0) ≤
      fixationProb (payoffFitness (fun k _ => (![3, 2, 1] : Fin 3 → ℝ) k) 1 2) 2 0 x ∧
    fixationProb (payoffFitness (fun k _ => (![3, 2, 1] : Fin 3 → ℝ) k) 1 2) 2 0 x ≤
      BirthDeathChain.fixationProb
        (highUp (payoffFitness (fun k _ => (![3, 2, 1] : Fin 3 → ℝ) k) 1 2) 2 0)
        (highDown (payoffFitness (fun k _ => (![3, 2, 1] : Fin 3 → ℝ) k) 1 2) 2 0) 2 (x.1 0) :=
  ((fixationProb_coupling_bounds const_rows_pos (w := 1) (by norm_num) le_rfl).2.1 2
    (by norm_num) 0).2.2.2.1 x

-- The monomorphic state of type A fixes A, and A never fixes from a state without A.
example : fixationProb (constFitness ![3, 2, 1]) 2 0 (vertex 2 0) = 1 :=
  fixationProb_vertex_self (positiveFitness_const (by intro k; fin_cases k <;> norm_num)) 0

example : fixationProb (constFitness ![3, 2, 1]) 2 0 ⟨![0, 1, 1], by decide⟩ = 0 :=
  fixationProb_of_absent (by norm_num) rfl

end DomainsTest.Biology.Ecology.ThreeStrategyMoran
