/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson

public section

namespace MathlibExt.GameTheory.NondegenerateSupports

open Convexity LemkeHowsonWanted

/-- **Equilibrium supports have equal size in a nondegenerate bimatrix game.** If neither
player ever has more pure best responses than the number of actions used by the opponent's
mixture, then at every Nash equilibrium both players use the same number of pure actions.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §3.13, Definition 3.5 and Proposition 3.6, pp. 93–94. -/
theorem support_card_eq {M N : Type*} [Fintype M] [Fintype N] {A B : M → N → ℝ}
    (hnd : IsNondegenerate A B) {x : StdSimplex ℝ M} {y : StdSimplex ℝ N}
    (he : IsBimatrixNash A B x y) : x.weights.support.card = y.weights.support.card := by
  obtain ⟨hx, hy⟩ := (isBimatrixNash_iff A B x y).mp he
  have row : x.weights.support ⊆ bestResponses₁ A y :=
    fun i hi => hx i (Finsupp.mem_support_iff.mp hi)
  have col : y.weights.support ⊆ bestResponses₂ B x :=
    fun j hj => hy j (Finsupp.mem_support_iff.mp hj)
  exact le_antisymm ((Finset.card_le_card row).trans (hnd.2 y))
    ((Finset.card_le_card col).trans (hnd.1 x))

end MathlibExt.GameTheory.NondegenerateSupports
