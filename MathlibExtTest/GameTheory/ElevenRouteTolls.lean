/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ElevenRouteTolls
import Mathlib.Tactic

/-! # Margins, correlations and road identities in the unit-toll game -/

open Finset Convexity MathlibExt.GameTheory.ElevenRouteTolls
open MathlibExt.GameTheory.LemkeHowsonWanted (bilinPayoff)

namespace MathlibExtTest.ElevenRouteTolls

-- Two top routes differing only in their last parallel road share just their feeder.
-- Middle routes 7 and 9 differ only in a parallel entrance road, and share two roads.
example : toll 1 2 = 1 ∧ toll 7 9 = 2 ∧ toll 8 8 = 4 ∧ toll 0 10 = 0 := by
  unfold toll; norm_cast

-- The given road list really reaches the sink, but dropping its initial feeder breaks it.
example : walk 0 [8,10,12,13] ∧ ¬ walk 0 [10,12,13] := by
  constructor
  · apply (complete_routes.2 _).mpr; exact ⟨10, rfl⟩
  · intro h
    have := (complete_routes.2 _).mp h; exact (by decide : ¬ ∃ i, route i = [10,12,13]) this

private abbrev Law := StdSimplex ℝ (Fin 11)
private noncomputable def lottery (m : Fin 11 → ℕ) (h : ∑ i, m i = 439) : Law :=
  StdSimplex.ofWeights (fun i => m i / 439) (fun i => by positivity) (by
    rw [← sum_div, ← Nat.cast_sum, h]; norm_num)

-- Middle weights (81,0;9,18;0,27) have the required margins but are not independent.
private noncomputable def correlated : Law :=
  lottery ![171,38,38,38,19,81,0,9,18,0,27] (by decide)

example : correlated.weights 6 = 0 ∧ strategy.weights 6 = 27/439 ∧
    (∀ p, 171/439 ≤ bilinPayoff toll correlated p) ∧
    (∀ p, bilinPayoff toll p correlated ≤ 171/439) := by
  obtain ⟨row, col⟩ := all_optimal_iff correlated
  refine ⟨by norm_num [correlated, lottery], by norm_num [strategy], row.mpr ?_, col.mpr ?_⟩ <;>
    norm_num [correlated, lottery]

-- Shifting one unit from route 6 to route 5 preserves branch and entrance masses but
-- breaks the exit margins, so this law is optimal for neither player.
private noncomputable def wrongExit : Law :=
  lottery ![171,38,38,38,19,55,26,18,9,18,9] (by decide)

example : ¬ (∀ p, 171/439 ≤ bilinPayoff toll wrongExit p) ∧
    ¬ (∀ p, bilinPayoff toll p wrongExit ≤ 171/439) := by
  obtain ⟨row, col⟩ := all_optimal_iff wrongExit
  rw [row, col]; norm_num [wrongExit, lottery]

end MathlibExtTest.ElevenRouteTolls
