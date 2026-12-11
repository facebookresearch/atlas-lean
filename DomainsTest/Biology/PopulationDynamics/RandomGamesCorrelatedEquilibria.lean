/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.RandomGamesCorrelatedEquilibria

open EvolutionaryGame.CorrelatedPayoffs

example (a b t : ℝ) : gamePolynomial 1 ![a, b] t = a + t * b := by
  simp [gamePolynomial, Fin.sum_univ_two]

example (r x y : ℝ) : gameKernel 1 r x y = 1 + r * x + r * y + x * y := by
  simp [gameKernel, Finset.sum_range_succ]
  ring

example (x y : ℝ) : gameKernel 2 0 x y = 1 + 4 * (x * y) + (x * y) ^ 2 := by
  norm_num [gameKernel, Finset.sum_range_succ, Nat.choose]

example (n : ℕ) (x y : ℝ) : gameKernel n 1 x y = (1 + x) ^ n * (1 + y) ^ n := by
  simp [gameKernel]

open MeasureTheory in
example : (∫ b, (internalCount 1 (fun i ↦ b i) : ℝ) ∂payoffLaw 1 0) = 1 / 2 := by
  rw [expected_internalCount_two_players (r := 0) ⟨le_rfl, zero_le_one⟩, Real.arccos_zero]
  field_simp [Real.pi_ne_zero]

example : internalCount 2 ![1, -1, 1] = 1 := by
  have hP (y : ℝ) : gamePolynomial 2 ![1, -1, 1] y = (y - 1) ^ 2 := by
    unfold gamePolynomial
    change (∑ k : Fin 3, ((Nat.choose 2 k : ℝ) * y ^ (k : ℕ)) * ![1, -1, 1] k) = _
    rw [Fin.sum_univ_three]
    norm_num [Nat.choose]
    ring
  have hs : {y : ℝ | 0 < y ∧ gamePolynomial 2 ![1, -1, 1] y = 0} = {1} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hP, sq_eq_zero_iff, sub_eq_zero]
    exact ⟨And.right, fun h ↦ ⟨h ▸ zero_lt_one, h⟩⟩
  simp [internalCount, hs]
