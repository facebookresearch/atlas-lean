/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.KemenyEdgeCases
public import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Tactic.FinCases

/-!
# Kemeny rankings with few alternatives or no voters: examples

* Zero and one alternative, on `Fin 0`, `Fin 1`, `Empty` and `Unit`: one ranking, both counts `0`.
* No voters, with four alternatives (`Fin 4`) and with the alternatives `Bool`, for the voter types
  `Fin 0` and `Empty`: scores `0` and every ranking optimal.
* Negative controls: with two alternatives there are two different rankings at nonzero distance,
  and with one voter not every ranking is a Kemeny ranking, so neither hypothesis can be dropped.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.SocialChoice.KemenyEdgeCases

open MathlibExt.Order
open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.Matching.StableMechanism

/-! ### At most one alternative -/

example : ∃ r : StrictTotalOrder (Fin 0), ∀ s, s = r :=
  StrictTotalOrder.exists_forall_eq_of_card_le_one (by decide)

example : ∃ r : StrictTotalOrder (Fin 1), ∀ s, s = r :=
  StrictTotalOrder.exists_forall_eq_of_card_le_one (by decide)

example : ∃ r : StrictTotalOrder Empty, ∀ s, s = r :=
  StrictTotalOrder.exists_forall_eq_of_card_le_one (by simp)

example : ∃ r : StrictTotalOrder Unit, ∀ s, s = r :=
  StrictTotalOrder.exists_forall_eq_of_card_le_one (by simp)

example (r s : StrictTotalOrder (Fin 0)) : kendallTau r s = 0 ∧ pairAgreement r s = 0 :=
  ⟨kendallTau_eq_zero_of_card_le_one (by decide) r s,
    pairAgreement_eq_zero_of_card_le_one (by decide) r s⟩

example (r s : StrictTotalOrder (Fin 1)) : kendallTau r s = 0 ∧ pairAgreement r s = 0 :=
  ⟨kendallTau_eq_zero_of_card_le_one (by decide) r s,
    pairAgreement_eq_zero_of_card_le_one (by decide) r s⟩

example (r s : StrictTotalOrder Unit) : kendallTau r s = 0 ∧ pairAgreement r s = 0 :=
  ⟨kendallTau_eq_zero_of_card_le_one (by simp) r s,
    pairAgreement_eq_zero_of_card_le_one (by simp) r s⟩

/-- The only ranking of one alternative ranks nothing, and agrees with itself on `0 = choose 1 2`
pairs. -/
example (r : StrictTotalOrder (Fin 1)) : ¬ r.lt 0 0 ∧ pairAgreement r r = 0 :=
  ⟨StrictTotalOrder.not_lt_of_card_le_one (by decide) r 0 0,
    (pairAgreement_self r).trans (by decide)⟩

/-! ### No voters -/

/-- No voters, four alternatives. -/
def noVotersFour : Profile (Fin 4) (Fin 0) := fun i => i.elim0

example (r : StrictTotalOrder (Fin 4)) :
    kemenyScore noVotersFour r = 0 ∧ kemenyAgreement noVotersFour r = 0 :=
  ⟨kemenyScore_of_isEmpty _ r, kemenyAgreement_of_isEmpty _ r⟩

example : kemenyRankings noVotersFour = Set.univ := kemenyRankings_of_isEmpty _

/-- No voters, alternatives `Bool`, voters `Empty`. -/
def noVotersBool : Profile Bool Empty := fun i => i.elim

example : kemenyRankings noVotersBool = Set.univ := kemenyRankings_of_isEmpty _

example (r : StrictTotalOrder Bool) : kemenyAgreement noVotersBool r = 0 :=
  kemenyAgreement_of_isEmpty _ r

/-- Consistent with the complement `n * choose m 2` at `n = 0`. -/
example (r : StrictTotalOrder (Fin 4)) :
    kemenyScore noVotersFour r + kemenyAgreement noVotersFour r =
      Fintype.card (Fin 0) * (Fintype.card (Fin 4)).choose 2 :=
  kemenyScore_add_kemenyAgreement _ r

/-! ### Negative controls -/

/-- `0 ≻ 1`. -/
def up : StrictTotalOrder (Fin 2) := rankOrder ![0, 1] (by decide)
/-- `1 ≻ 0`. -/
def down : StrictTotalOrder (Fin 2) := rankOrder ![1, 0] (by decide)

/-- With two alternatives the rankings are not unique. -/
theorem up_ne_down : up ≠ down := fun h => by
  have : up.lt 0 1 := by unfold up; decide
  rw [h] at this
  revert this
  unfold down
  decide

/-- With two alternatives the distance is not always `0`. -/
example : kendallTau up down ≠ 0 := fun h => up_ne_down (kendallTau_eq_zero_iff.mp h)

/-- With one voter `up`, the ranking `down` is not a Kemeny ranking. -/
example : down ∉ kemenyRankings (fun _ : Unit => up) := by
  intro hd
  have hle := hd up
  have h0 : kemenyScore (fun _ : Unit => up) up = 0 := by simp [kemenyScore, kendallTau_self]
  rw [h0, Nat.le_zero] at hle
  have h1 : kemenyScore (fun _ : Unit => up) down = kendallTau up down := by simp [kemenyScore]
  rw [h1, kendallTau_eq_zero_iff] at hle
  exact up_ne_down hle

end MathlibExtTest.GameTheory.SocialChoice.KemenyEdgeCases
