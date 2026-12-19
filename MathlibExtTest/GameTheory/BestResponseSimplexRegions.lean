/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BestResponseSimplexRegions
import Mathlib.Tactic.Linarith

open Convexity MathlibExt.GameTheory Set

namespace MathlibExtTest.GameTheory.BestResponseSimplexRegions

private def payoff : Bool → Fin 2 → ℝ
  | false => ![-1, -4]
  | true => ![-3, -2]

-- The first row wins on exactly half the probability segment, including the tie at its midpoint.
example (y : Fin 2 → ℝ) : y ∈ bestResponseRegion payoff false ↔
    (0 ≤ y 0 ∧ 0 ≤ y 1) ∧ y 0 + y 1 = 1 ∧ y 1 ≤ y 0 := by
  rw [bestResponseRegion_eq_halfspaces]
  simp [Fin.forall_fin_two, Fin.sum_univ_two, Subtype.forall, dotProduct, payoff]
  constructor
  · rintro ⟨⟨hn, ht⟩, h⟩
    exact ⟨hn, ht, by linarith⟩
  · rintro ⟨hn, ht, h⟩
    exact ⟨⟨hn, ht⟩, by linarith⟩

-- The pure opponent `false` makes column 0 optimal but not column 1 (payoffs −1 and −4).
example : let x := StdSimplex.single (R := ℝ) false
    (x.weights : Bool → ℝ) ∈ bestResponseRegion (Function.swap payoff) (0 : Fin 2) ∧
    (x.weights : Bool → ℝ) ∉ bestResponseRegion (Function.swap payoff) (1 : Fin 2) := by
  dsimp only
  simp only [weights_mem_bestResponseRegion_swap_iff]
  norm_num [LemkeHowsonWanted.bestResponses₂, Fin.forall_fin_two, payoff, StdSimplex.single]

-- Even with a nonempty opponent simplex, a strictly dominated row can have empty region.
example : bestResponseRegion (fun (b : Bool) (_ : Unit) => if b then (-1 : ℝ) else -2) false = ∅ := by
  rw [bestResponseRegion_eq_halfspaces]
  apply eq_empty_iff_forall_notMem.mpr
  rintro y ⟨⟨_, ht⟩, h⟩
  have hsum : y () = 1 := by simpa using ht
  have hgap := mem_iInter.mp h (⟨true, by decide⟩ : {b : Bool // b ≠ false})
  norm_num [dotProduct, Pi.sub_apply, hsum] at hgap

end MathlibExtTest.GameTheory.BestResponseSimplexRegions
