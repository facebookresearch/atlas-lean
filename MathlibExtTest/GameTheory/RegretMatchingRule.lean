/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.RegretMatchingRule

/-! Import-client tests for `MathlibExt.GameTheory.RegretMatchingRule`. -/

namespace MathlibExtTest.RegretMatchingRule

open MathlibExt.GameTheory.RegretMatchingRule
open MathlibExt.GameTheory.RegretMatchingWanted (regretMatching)
open MathlibExt.GameTheory.CorrelatedEquilibrium (condRegret IsCorrelatedEq switchGain)

/-- A game where nobody's cost depends on anything: every conditional regret is `0`, so
regret matching repeats the last action. -/
def flatCost (_ : Fin 2) (_ : Fin 2 → Fin 3) : ℝ := 7

def twoRounds : Fin 2 → Fin 2 → Fin 3 := ![fun _ => 0, fun _ => 1]

example (μ : ℝ) (k : Fin 3) :
    regretMatching (S := fun _ : Fin 2 => Fin 3) flatCost μ twoRounds 0 k =
      if k = 1 then 1 else 0 := by
  have := regretMatching_of_nonpos (S := fun _ : Fin 2 => Fin 3) flatCost μ twoRounds 0
    (fun l => by simp [condRegret, switchGain, flatCost]) k
  simpa [twoRounds] using this

example (μ : ℝ) : ∑ k, regretMatching (S := fun _ : Fin 2 => Fin 3) flatCost μ twoRounds 0 k = 1 :=
  sum_regretMatching (S := fun _ : Fin 2 => Fin 3) (t := 1) flatCost μ twoRounds 0

/-- Footnote 5 with `M = 7`, three actions: `μ = 29 > 28` gives a positive self-loop. -/
example : 0 < regretMatching (S := fun _ : Fin 2 => Fin 3) flatCost 29 twoRounds 0 1 := by
  have := regretMatching_last_pos (S := fun _ : Fin 2 => Fin 3) (cost := flatCost) (M := 7)
    (μ := 29) (fun _ _ => by norm_num [flatCost]) (i := 0)
    (by simp only [Fintype.card_fin]; norm_num) twoRounds
  simpa [twoRounds] using this

/-- Matching pennies-style costs on two actions: external equals the single conditional regret. -/
def pennyCost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ := if (s 0 = s 1) = (i = 0) then 0 else 1

example (play : Fin 4 → Fin 2 → Fin 2) :
    MathlibExt.GameTheory.NoRegretDynamics.regret (S := fun _ : Fin 2 => Fin 2) pennyCost play 0 1 =
      condRegret (S := fun _ : Fin 2 => Fin 2) pennyCost play 0 0 1 :=
  regret_eq_condRegret_of_card_eq_two _ _ (by simp) (by decide)

/-- Every finite game has a correlated equilibrium. -/
example : {ψ | IsCorrelatedEq (S := fun _ : Fin 2 => Fin 3) flatCost ψ 0}.Nonempty :=
  nonempty_correlatedEq flatCost

/-- Two actions, one round: the row player played `0` against `1` and switching to `1` would have
saved `2 = 2M` (with `M = 1`). -/
def matchCost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then (if s 0 = s 1 then -1 else 1) else 0

def oneRound : Fin 1 → Fin 2 → Fin 2 := fun _ => ![0, 1]

/-- Above the footnote-5 bound `μ > 2 M (|Sᵢ| - 1) = 2`, at `μ = 3`, the self-loop is `1 / 3`. -/
example : regretMatching (S := fun _ : Fin 2 => Fin 2) matchCost 3 oneRound 0 0 = 1 / 3 := by
  simp [regretMatching, condRegret, switchGain, matchCost, oneRound, Function.update]
  norm_num

/-- At the boundary `μ = 2` the self-loop vanishes: the strict bound is needed. -/
example : regretMatching (S := fun _ : Fin 2 => Fin 2) matchCost 2 oneRound 0 0 = 0 := by
  simp [regretMatching, condRegret, switchGain, matchCost, oneRound, Function.update]

/-- The general strict-inertia lemma applies at `μ = 3`. -/
example : 0 < regretMatching (S := fun _ : Fin 2 => Fin 2) matchCost 3 oneRound 0 0 :=
  regretMatching_last_pos (S := fun _ : Fin 2 => Fin 2) (cost := matchCost) (M := 1) (μ := 3)
    (fun i s => by unfold matchCost; split_ifs <;> norm_num) (i := 0)
    (by simp only [Fintype.card_fin]; norm_num) oneRound

end MathlibExtTest.RegretMatchingRule
