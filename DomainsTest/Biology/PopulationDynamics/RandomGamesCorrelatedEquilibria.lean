/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.RandomGamesCorrelatedEquilibria

open EvolutionaryGame.CorrelatedPayoffs

example (a b t : ℝ) : gamePolynomial 1 ![a,b] t = a + t*b := by
  simp [gamePolynomial, Fin.sum_univ_two]

example (r x y : ℝ) : gameKernel 1 r x y = 1 + r*x + r*y + x*y := by
  simp [gameKernel, Finset.sum_range_succ]
  ring

example (x y : ℝ) : gameKernel 2 0 x y = 1 + 4*(x*y) + (x*y)^2 := by
  norm_num [gameKernel, Finset.sum_range_succ, Nat.choose]
  <;> ring

example (n : ℕ) (x y : ℝ) : gameKernel n 1 x y = (1 + x)^n * (1 + y)^n := by
  simp [gameKernel]
