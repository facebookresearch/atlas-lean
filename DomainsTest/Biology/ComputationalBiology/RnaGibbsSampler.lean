/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.RnaGibbsSampler

open WantedExt.Biology.RnaGibbsRelaxationWanted

namespace RnaGibbsSamplerTest

-- The two-letter paths `UD` and `HH`.
def updown : Path 2 := ⟨![U, D], by unfold IsPath; decide⟩
def flat : Path 2 := ⟨![H, H], by unfold IsPath; decide⟩

-- A word that goes below zero is not a path.
example : ¬ IsPath (![D, U] : Word 2) := by unfold IsPath; decide

-- There are at most sixteen paths of length two (in fact five: `UD`, `HH`, `HI`, `IH`, `II`).
example : Fintype.card (Path 2) ≤ 16 := card_path_le 2

-- The Gibbs mass of `UD` is at least `exp (-4 (|α| + |β|))` over the number of paths.
example (α β : ℝ) :
    Real.exp (-(2 * (|α| + |β|)) * 2) / Fintype.card (Path 2) ≤ gibbs α β 2 updown :=
  le_gibbs α β 2 updown

-- The two transition probabilities between `UD` and `HH` pin the heat-bath weights `1 : e^{-α}`
-- and the factor `1/8`: only the adjacent-pair move connects the two paths.
example (α β : ℝ) :
    transition α β 2 updown flat = Real.exp (-α) / (8 * (1 + Real.exp (-α))) := by
  simp [transition, acceptedMass, pairProposal, colourProposal, verticalProposal,
    mixedProposal, average, wordMass, replacePair, swap, letterAt, vertical, horizontal,
    Fin.sum_univ_two, updown, flat, U, H, I, D, funext_iff, Fin.forall_fin_two]
  rw [div_div, mul_comm]

example (α β : ℝ) : transition α β 2 flat updown = 1 / (8 * (1 + Real.exp (-α))) := by
  simp [transition, acceptedMass, pairProposal, colourProposal, verticalProposal,
    mixedProposal, average, wordMass, replacePair, swap, letterAt, vertical, horizontal,
    Fin.sum_univ_two, updown, flat, U, H, I, D, funext_iff, Fin.forall_fin_two]
  ring

-- The chain holds at `UD` with probability at least one half.
example (α β : ℝ) : (1 / 2 : ℝ) ≤ transition α β 2 updown updown :=
  half_le_transition_self α β 2 updown

-- Detailed balance between `UD` and `HH`, and a positive-probability route from one to the other.
example (α β : ℝ) :
    gibbs α β 2 updown * transition α β 2 updown flat =
      gibbs α β 2 flat * transition α β 2 flat updown :=
  isDetailedBalance_transition α β 2 updown flat

example (α β : ℝ) : ∃ t : ℕ, 0 < (transition α β 2 ^ t) updown flat :=
  exists_transition_pow_pos α β 2 updown flat

-- The first two parts of the wanted statement, for every length.
example (α β : ℝ) (m : ℕ) (y : Path m) :
    ∑ x, gibbs α β m x * transition α β m x y = gibbs α β m y :=
  ((elementary_properties α β).2 m).2.2.2.2.2 y

end RnaGibbsSamplerTest
