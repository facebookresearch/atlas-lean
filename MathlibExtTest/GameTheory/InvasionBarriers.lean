/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.InvasionBarriers
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory
open LemkeHowsonWanted TwoByTwo InvasionBarriers

namespace MathlibExtTest.GameTheory.InvasionBarriers

private noncomputable def coin (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) := firstProbEquiv.symm ⟨v, hv⟩
private theorem wt (v : ℝ) (hv) : (coin v hv).weights 0 = v := by simp [coin]

-- The second table's interior Nash mix ties an invader at entry, then loses as soon as it spreads.
example : let x := coin (1 / 2) (by constructor <;> norm_num)
    let z := coin (3 / 4) (by constructor <;> norm_num)
    IsBimatrixNash (game true) (Function.swap (game true)) x x ∧
    (¬ EvolutionaryGame.IsEvolutionarilyStable (bilinPayoff (game true)) x) ∧
    advantage true x z 0 = 0 ∧ advantage true x z (1 / 5) = -1 / 20 := by
  intro x z; norm_num [nash_iff, stable_iff, advantage_formula, x, z, wt]

-- Pure B resists the same mixed invader regardless of its frequency in the first table.
example (e : ℝ) : let x : StdSimplex ℝ (Fin 2) := .single 1
    let z := coin (3 / 4) (by constructor <;> norm_num)
    advantage false x z e = 3 / 4 := by
  intro x z; rw [advantage_formula]; norm_num [x, z, wt, StdSimplex.weights_single]

-- For a pure A resident in the second table, the opposite pure type ties at half and wins above it.
-- A genuinely mixed type still loses at half.
example : let x : StdSimplex ℝ (Fin 2) := .single 0
    let b : StdSimplex ℝ (Fin 2) := .single 1
    let z := coin (1 / 4) (by constructor <;> norm_num)
    advantage true x b (1 / 2) = 0 ∧ advantage true x b (3 / 5) = -2 / 5 ∧
      advantage true x z (1 / 2) = 3 / 8 := by
  intro x b z; norm_num [advantage_formula, x, b, z, wt, StdSimplex.weights_single]

-- Endpoints that match are coordination equilibria; a mismatched pair is not.
example : let a : StdSimplex ℝ (Fin 2) := .single 0
    let b : StdSimplex ℝ (Fin 2) := .single 1
    IsBimatrixNash (game true) (Function.swap (game true)) b b ∧
    ¬ IsBimatrixNash (game true) (Function.swap (game true)) a b := by
  intro a b; norm_num [nash_iff, a, b, StdSimplex.weights_single]

#print axioms MathlibExt.GameTheory.InvasionBarriers.nash_iff
#print axioms MathlibExt.GameTheory.InvasionBarriers.stable_iff
#print axioms MathlibExt.GameTheory.InvasionBarriers.pure_barrier

end MathlibExtTest.GameTheory.InvasionBarriers
