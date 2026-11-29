/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MixedStrategyDominance
import Mathlib.Tactic.NormNum

/-! # Tests for mixed-strategy dominance

The half-half mixture over rows 1 and 2 costs 2 in each column. Pure row 0 has configurable
costs, so the same table tests strict improvement, ties, margins, and opponent restrictions.
-/

namespace MathlibExtTest.GameTheory.MixedStrategyDominance

open Convexity MathlibExt.GameTheory
open scoped BigOperators

private abbrev Move : Bool → Type
  | false => Fin 3
  | true => Bool

private instance (i : Bool) : Fintype (Move i) := by
  cases i
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype Bool)

private def rowCost (l r : ℝ) (a : Fin 3) (col : Bool) : ℝ :=
  if a = 0 then (if col then r else l)
  else if a = 1 then (if col then 4 else 0) else (if col then 0 else 4)

private def game (l r : ℝ) : StrategicGame Bool Move where
  payoff i σ := if i then 0 else -rowCost l r (σ false) (σ true)
  strategy_nonempty
    | false => ⟨0⟩
    | true => ⟨false⟩

private def profile (col : Bool) : (i : Bool) → Move i
  | false => 0
  | true => col

private noncomputable def halfMix : StdSimplex ℝ (Move false) :=
  StdSimplex.duple 1 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private theorem pure_cost (l r : ℝ) (σ : ∀ i, Move i) (a : Move false) :
    -(game l r).payoff false (Function.update σ false a) = rowCost l r a (σ true) := by
  simp [game]

private theorem half_mix_cost (l r : ℝ) (σ : ∀ i, Move i) :
    (∑ a : Move false, halfMix.weights a * (-(game l r).payoff false (Function.update σ false a))) =
      2 := by
  simp only [pure_cost]
  change (∑ a : Fin 3, halfMix.weights a * rowCost l r a (σ true)) = 2
  cases h : σ true <;>
    norm_num [Fin.sum_univ_succ, halfMix, Finsupp.single_apply, rowCost, h]

-- A true mixture can win strictly where neither pure row in its support does.
example : (game 3 3).IsStrictlyDominatedByMixed false 0 halfMix := by
  intro σ _
  rw [half_mix_cost, pure_cost]
  cases h : σ true <;> norm_num [rowCost, h]

example (b : Move false) (hb : b = 1 ∨ b = 2) :
    ¬ (game 3 3).IsStrictlyDominatedByMixed false 0 (StdSimplex.single b) := by
  intro h
  obtain rfl | rfl := hb
  · have bad := h (profile true) (fun _ _ ↦ Set.mem_univ _)
    norm_num [pure_cost, Fin.sum_univ_succ, StdSimplex.weights_single,
      Finsupp.single_apply, profile, rowCost] at bad
  · have bad := h (profile false) (fun _ _ ↦ Set.mem_univ _)
    norm_num [pure_cost, Fin.sum_univ_succ, StdSimplex.weights_single,
      Finsupp.single_apply, profile, rowCost] at bad

-- One tie is allowed, provided there is a strict improvement in the other column.
example : (game 3 2).IsWeaklyDominatedByMixed false 0 halfMix := by
  constructor
  · intro σ _
    rw [half_mix_cost, pure_cost]
    cases h : σ true <;> norm_num [rowCost, h]
  · refine ⟨profile false, fun _ _ ↦ Set.mem_univ _, ?_⟩
    rw [half_mix_cost, pure_cost]
    norm_num [profile, rowCost]

example : ¬ (game 3 2).IsStrictlyDominatedByMixed false 0 halfMix := by
  intro h
  have tie := h (profile true) (fun _ _ ↦ Set.mem_univ _)
  rw [half_mix_cost, pure_cost] at tie
  norm_num [profile, rowCost] at tie

example : ¬ (game 2 2).IsWeaklyDominatedByMixed false 0 halfMix := by
  rintro ⟨_, σ, _, better⟩
  rw [half_mix_cost, pure_cost] at better
  cases h : σ true <;> norm_num [rowCost, h] at better

-- The minimum gap is included, but a larger margin fails.
example : (game 3 3).IsEpsilonStrictlyDominatedByMixed false 0 halfMix 1 := by
  intro σ _
  rw [half_mix_cost, pure_cost]
  cases h : σ true <;> norm_num [rowCost, h]

example : ¬ (game 3 3).IsEpsilonStrictlyDominatedByMixed false 0 halfMix 2 := by
  intro h
  have bad := h (profile true) (fun _ _ ↦ Set.mem_univ _)
  rw [half_mix_cost, pure_cost] at bad
  norm_num [profile, rowCost] at bad

example : (game 2 2).IsEpsilonStrictlyDominatedByMixed false 0 halfMix 0 := by
  intro σ _
  rw [half_mix_cost, pure_cost]
  cases h : σ true <;> norm_num [rowCost, h]

example : (game 3 1).IsEpsilonStrictlyDominatedByMixed false 0 halfMix (-1) := by
  intro σ _
  rw [half_mix_cost, pure_cost]
  cases h : σ true <;> norm_num [rowCost, h]

private def onlyLeft : ∀ i, Set (Move i)
  | false => ∅
  | true => {false}

private theorem opponent_mem : true ∈ (Finset.univ : Finset Bool).erase false :=
  Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩

-- The right column defeats strict domination unless it is excluded; the empty row set is ignored.
example : ¬ (game 3 1).IsStrictlyDominatedByMixed false 0 halfMix := by
  intro h
  have bad := h (profile true) (fun _ _ ↦ Set.mem_univ _)
  rw [half_mix_cost, pure_cost] at bad
  norm_num [profile, rowCost] at bad

example : (game 3 1).IsStrictlyDominatedByMixed false 0 halfMix onlyLeft := by
  intro σ h
  have left : σ true = false := h true opponent_mem
  rw [half_mix_cost, pure_cost]
  norm_num [rowCost, left]

example : (game 3 1).IsStrictlyDominatedByMixed false 0 halfMix (fun _ ↦ ∅) := by
  intro σ h
  exact (h true opponent_mem).elim

example : (game 3 1).IsEpsilonStrictlyDominatedByMixed false 0 halfMix 10 (fun _ ↦ ∅) := by
  intro σ h
  exact (h true opponent_mem).elim

example : ¬ (game 3 1).IsWeaklyDominatedByMixed false 0 halfMix (fun _ ↦ ∅) := by
  rintro ⟨_, _, h, _⟩
  exact (h true opponent_mem).elim

private def dominantGame : StrategicGame Bool Move where
  payoff _ σ := if σ false = 1 then 1 else 0
  strategy_nonempty := (game 3 3).strategy_nonempty

-- Client of the public bridge: the unique best row strictly dominates row 0 as a point mass.
example : dominantGame.IsStrictlyDominatedByMixed false 0 (StdSimplex.single 1) := by
  apply DominantStrategy.IsStrictlyDominant.isStrictlyDominatedByMixed_single
  · intro σ a ha
    norm_num [dominantGame, ha]
  · decide

end MathlibExtTest.GameTheory.MixedStrategyDominance
