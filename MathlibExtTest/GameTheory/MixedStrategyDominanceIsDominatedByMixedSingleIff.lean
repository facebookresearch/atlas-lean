/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MixedStrategyDominanceIsDominatedByMixedSingleIff
import Mathlib.Tactic.NormNum

/-! # Tests for point-mass mixed domination

Two-player games with `Bool` strategies: `strictGame` pays the row strategy plus a
column bonus, so row `true` beats row `false` by one in both columns; `weakGame` ties
both rows at five when the column is `true` and keeps the gap of one otherwise. The
tests use `isDominatedByMixed_single_iff` in both directions for strict, weak and
ε-strict domination, unrestricted and under the opponent restrictions `onlyFalse` and
`onlyTrue`. Restricting to the tying column drops the strict witness, so weak
domination fails there.
-/

namespace MathlibExtTest.GameTheory.MixedStrategyDominanceIsDominatedByMixedSingleIff

open Convexity MathlibExt.GameTheory
open MathlibExt.GameTheory.MixedStrategyDominanceWanted (isDominatedByMixed_single_iff)
open scoped BigOperators

private abbrev S : Bool → Type
  | _ => Bool

private instance : ∀ i, Fintype (S i) := fun _ => inferInstanceAs (Fintype Bool)

private def strictGame : StrategicGame Bool S where
  payoff i σ := if i then 0 else (if σ false then 1 else 0) + (if σ true then 10 else 0)
  strategy_nonempty := fun _ => ⟨false⟩

private def weakGame : StrategicGame Bool S where
  payoff i σ := if i then 0 else if σ true then 5 else (if σ false then 1 else 0)
  strategy_nonempty := fun _ => ⟨false⟩

private def profile (col : Bool) : ∀ i, S i
  | false => false
  | true => col

-- Strict domination holds in both columns, so the pure comparison gives the mixed one.
example : strictGame.IsStrictlyDominatedByMixed false false (StdSimplex.single true) := by
  have h := (isDominatedByMixed_single_iff strictGame false false true (0 : ℝ)).1
  apply h.mpr
  intro σ _
  simp [strictGame]

-- The mixed strict statement also converts back to the pure comparison.
example : (∀ σ : ∀ i, S i, (∀ j ∈ Finset.univ.erase false, σ j ∈ Set.univ) →
    -strictGame.payoff false (Function.update σ false true) <
      -strictGame.payoff false (Function.update σ false false)) := by
  have h := (isDominatedByMixed_single_iff strictGame false false true (0 : ℝ)).1
  have hmixed : strictGame.IsStrictlyDominatedByMixed false false (StdSimplex.single true) := by
    apply h.mpr
    intro σ _
    simp [strictGame]
  exact h.mp hmixed

-- Weak domination holds via a tie in column `true` and a strict win in column `false`.
example : weakGame.IsWeaklyDominatedByMixed false false (StdSimplex.single true) := by
  have h := (isDominatedByMixed_single_iff weakGame false false true (0 : ℝ)).2.1
  apply h.mpr
  constructor
  · intro σ _
    cases hc : σ true <;> simp [weakGame, hc]
  · refine ⟨profile false, fun _ _ ↦ Set.mem_univ _, ?_⟩
    norm_num [profile, weakGame]

-- The tie in column `true` defeats strict domination.
example : ¬ weakGame.IsStrictlyDominatedByMixed false false (StdSimplex.single true) := by
  intro hmixed
  have h := (isDominatedByMixed_single_iff weakGame false false true (0 : ℝ)).1
  have hpure := h.mp hmixed
  have tie := hpure (profile true) (fun _ _ ↦ Set.mem_univ _)
  norm_num [profile, weakGame] at tie

-- The uniform gap of one allows margin one but not margin two.
example : strictGame.IsEpsilonStrictlyDominatedByMixed false false (StdSimplex.single true) 1 := by
  have h := (isDominatedByMixed_single_iff strictGame false false true (1 : ℝ)).2.2
  apply h.mpr
  intro σ _
  simp [strictGame]

example : ¬ strictGame.IsEpsilonStrictlyDominatedByMixed false false
    (StdSimplex.single true) 2 := by
  intro hmixed
  have h := (isDominatedByMixed_single_iff strictGame false false true (2 : ℝ)).2.2
  have hpure := h.mp hmixed
  have bad := hpure (profile false) (fun _ _ ↦ Set.mem_univ _)
  norm_num [profile, strictGame] at bad

private def onlyFalse : ∀ i, Set (S i)
  | false => Set.univ
  | true => {false}

private def onlyTrue : ∀ i, Set (S i)
  | false => Set.univ
  | true => {true}

private theorem opponent_mem : true ∈ (Finset.univ : Finset Bool).erase false :=
  Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩

-- Excluding the tying column restores strict domination.
example : weakGame.IsStrictlyDominatedByMixed false false (StdSimplex.single true) onlyFalse := by
  have h := (isDominatedByMixed_single_iff weakGame false false true (0 : ℝ) onlyFalse).1
  apply h.mpr
  intro σ hR
  have left : σ true = false := hR true opponent_mem
  simp [weakGame, left]

-- The same restriction keeps weak domination, via its pure form.
example : weakGame.IsWeaklyDominatedByMixed false false (StdSimplex.single true) onlyFalse := by
  have h := (isDominatedByMixed_single_iff weakGame false false true (0 : ℝ) onlyFalse).2.1
  apply h.mpr
  constructor
  · intro σ hR
    have left : σ true = false := hR true opponent_mem
    simp [weakGame, left]
  · refine ⟨profile false, fun j _ ↦ ?_, ?_⟩
    · cases j <;> simp [profile, onlyFalse]
    · norm_num [profile, weakGame]

-- Keeping only the tying column drops the strict witness, so weak domination fails.
example : ¬ weakGame.IsWeaklyDominatedByMixed false false (StdSimplex.single true) onlyTrue := by
  intro hmixed
  have h := (isDominatedByMixed_single_iff weakGame false false true (0 : ℝ) onlyTrue).2.1
  obtain ⟨_, σ, hR, hlt⟩ := h.mp hmixed
  have left : σ true = true := hR true opponent_mem
  simp [weakGame, left] at hlt

end MathlibExtTest.GameTheory.MixedStrategyDominanceIsDominatedByMixedSingleIff
