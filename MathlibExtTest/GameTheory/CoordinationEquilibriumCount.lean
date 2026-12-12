/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoordinationEquilibriumCount
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic.NormNum

open Convexity MathlibExt.GameTheory.LemkeHowsonWanted MathlibExt.GameTheory.IdentityCoordination

namespace MathlibExtTest.GameTheory.CoordinationEquilibriumCount

-- A genuinely mixed equilibrium on a proper subset of three actions.
private def pair : Finset (Fin 3) := {0, 2}
private noncomputable def play := StdSimplex.subBarycenter (K := ℝ) pair (by decide)

example : play.weights 0 = 1 / 2 ∧ play.weights 1 = 0 ∧ play.weights 2 = 1 / 2 ∧
    IsBimatrixNash payoff payoff play play := by
  refine ⟨?_, ?_, ?_, (nash_iff_uniform ..).mpr ⟨pair, by decide, rfl, rfl⟩⟩ <;>
    norm_num [play, StdSimplex.subBarycenter, pair, Finsupp.single_apply]

-- Matching each other's pure move is necessary for a pure equilibrium.
example : ¬ IsBimatrixNash payoff payoff (StdSimplex.single (0 : Fin 2))
    (StdSimplex.single (1 : Fin 2)) := by
  rintro h
  obtain ⟨_, _, h₀, h₁⟩ := (nash_iff_uniform ..).mp h
  have he := congrArg (fun p : StdSimplex ℝ (Fin 2) => p.weights 0) (h₀.trans h₁.symm)
  norm_num [StdSimplex.single] at he

-- Full common support does not suffice: both players using weights (1/3, 2/3) is not Nash.
private noncomputable def biased : StdSimplex ℝ Bool :=
  StdSimplex.ofWeights (fun i => if i then 2 / 3 else 1 / 3)
    (fun i => by cases i <;> norm_num) (by norm_num)

example : ¬ IsBimatrixNash payoff payoff biased biased := by
  intro h
  have hh := (isBimatrixNash_iff payoff payoff biased biased).mp h |>.1 false
    (by norm_num [biased])
  have hbest : ∀ j : Bool, biased.weights j ≤ biased.weights false := by
    simpa [bestResponses₁, payoff, ite_mul] using hh
  have := hbest true
  norm_num [biased] at this

-- No six-entry list can contain all equilibria of the three-action game.
example (out : List (StdSimplex ℝ (Fin 3) × StdSimplex ℝ (Fin 3))) (hlen : out.length = 6) :
    ∃ p, IsBimatrixNash payoff payoff p.1 p.2 ∧ p ∉ out := by
  by_contra! h
  have hb := length_ge_of_lists_all_nash out h
  norm_num [hlen] at hb

end MathlibExtTest.GameTheory.CoordinationEquilibriumCount
