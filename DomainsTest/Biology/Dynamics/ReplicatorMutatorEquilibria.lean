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
* The Snowdrift game with `T = 3/2`, `S = 1/2` and `q = 1/4` has two equilibria in `[0, 1]`.
* The Harmony game with `T = S = 1/2`, where the quadratic factor degenerates to a linear
  function, also has two.
* The two-player field at `x = 1` is `-q`, which is `-1/4` at `q = 1/4`, so `x = 1` is no
  equilibrium there.
* For two players with the payoffs of a social dilemma, the equilibrium polynomial has constant
  coefficient `0` and leading coefficient `c 3 = q`.
-/

namespace DomainsTest.Biology.Dynamics.ReplicatorMutatorEquilibria

open Domains.Biology.Dynamics.ReplicatorMutator
open Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma (numEquilibria)

example (a : ℕ → ℝ) (x : ℝ) : payoffAvg 2 a x = a 0 * (1 - x) + a 1 * x := by
  simp [payoffAvg, Finset.sum_range_succ]

example : numEquilibria (3 / 2) (1 / 2) (1 / 4) = 2 :=
  numEquilibria_eq_two (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)

example : numEquilibria (1 / 2) (1 / 2) (1 / 4) = 2 :=
  numEquilibria_eq_two (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)

example : replicatorMutatorField 2 (1 / 4) (dilemmaRow (1 / 2)) (dilemmaCol (1 / 2)) 1 =
    -(1 / 4) := by
  rw [(replicatorMutatorField_two (1 / 4) (1 / 2) (1 / 2) 1).2]
  norm_num

example (q T S : ℝ) : (equilibriumPoly 2 q (dilemmaRow S) (dilemmaCol T)).coeff 0 = 0 := by
  rw [(coeff_equilibriumPoly 2 le_rfl q _ _).1]
  simp [dilemmaCol]

example (q T S : ℝ) : (equilibriumPoly 2 q (dilemmaRow S) (dilemmaCol T)).coeff 3 = q := by
  rw [(coeff_equilibriumPoly 2 le_rfl q _ _).2.2.2.2.1]
  simp [dilemmaRow]

end DomainsTest.Biology.Dynamics.ReplicatorMutatorEquilibria
