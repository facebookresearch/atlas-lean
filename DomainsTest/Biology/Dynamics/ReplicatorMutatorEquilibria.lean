/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReplicatorMutatorEquilibria
import Mathlib.Tactic.NormNum

/-! # Tests for the equilibria of the replicator–mutator dynamics

* For two players the average payoff is `a 0 (1 - x) + a 1 x`.
* The Snowdrift game with `T = 3/2`, `S = 1/2` and `q = 1/4` has `x = 0` as an equilibrium and
  exactly one interior equilibrium.
* The Harmony game with `T = S = 1/2`, where the quadratic degenerates to a linear function,
  has the same two equilibria.
* Negative witness: at `T = S = 1/2` and `q = 1/4` the field at `x = 1` is `-1/4`, so `x = 1`
  is no equilibrium and the interval `(0, 1)` of the reduction cannot be widened to `(0, 1]`.
-/

namespace DomainsTest.Biology.Dynamics.ReplicatorMutatorEquilibria

open Domains.Biology.Dynamics.ReplicatorMutator

example (a : ℕ → ℝ) (x : ℝ) : payoffAvg 2 a x = a 0 * (1 - x) + a 1 * x := by
  simp [payoffAvg, Finset.sum_range_succ]

example : replicatorMutatorField 2 (1 / 4) (dilemmaRow (1 / 2)) (dilemmaCol (3 / 2)) 0 = 0 ∧
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧
      replicatorMutatorField 2 (1 / 4) (dilemmaRow (1 / 2)) (dilemmaCol (3 / 2)) x = 0 :=
  two_player_dilemma_equilibria (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)

example : replicatorMutatorField 2 (1 / 4) (dilemmaRow (1 / 2)) (dilemmaCol (1 / 2)) 0 = 0 ∧
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧
      replicatorMutatorField 2 (1 / 4) (dilemmaRow (1 / 2)) (dilemmaCol (1 / 2)) x = 0 :=
  two_player_dilemma_equilibria (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)

-- Negative witness: the boundary point `x = 1` is no equilibrium here.
example : replicatorMutatorField 2 (1 / 4) (dilemmaRow (1 / 2)) (dilemmaCol (1 / 2)) 1 =
    -(1 / 4) := by
  rw [(replicatorMutatorField_two (1 / 4) (1 / 2) (1 / 2) 1).1]
  norm_num

end DomainsTest.Biology.Dynamics.ReplicatorMutatorEquilibria
