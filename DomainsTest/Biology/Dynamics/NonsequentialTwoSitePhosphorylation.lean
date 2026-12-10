/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.NonsequentialTwoSitePhosphorylation

/-! # Checks for nonsequential two-site phosphorylation -/

namespace DomainsTest.Biology.NonsequentialTwoSitePhosphorylation

open WantedExt.Biology.NonsequentialTwoSitePhosphorylationWanted
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- Unit rate constants: every active reaction proceeds at rate one. -/
private def unitRates (processiveE processiveF : Bool) :
    ActiveReaction processiveE processiveF → ℝ := fun _ => 1

/-- Every unit rate constant is positive. -/
private theorem unitRates_pos (processiveE processiveF : Bool) :
    ∀ r, 0 < unitRates processiveE processiveF r := fun _ => one_pos

/-- Unit concentrations: every species is present at concentration one. -/
private def unitConc : Species → ℝ := fun _ => 1

/-- Every unit concentration is nonnegative. -/
private theorem unitConc_nonneg : ∀ s, 0 ≤ unitConc s := fun _ => zero_le_one

-- The network has twelve species, six intermediates and eight catalytic steps.
example : Fintype.card Species = 12 :=
  (nonsequentialTwoSitePhosphorylation false false (unitRates false false)
    (unitRates_pos false false) unitConc unitConc_nonneg).1

example : Fintype.card Intermediate = 6 :=
  (nonsequentialTwoSitePhosphorylation false false (unitRates false false)
    (unitRates_pos false false) unitConc unitConc_nonneg).2.1

example : Fintype.card CatalyticStep = 8 :=
  (nonsequentialTwoSitePhosphorylation false false (unitRates false false)
    (unitRates_pos false false) unitConc unitConc_nonneg).2.2.1

-- With distributive enzymes there are twenty active reactions.
example : Fintype.card (ActiveReaction false false) = 20 :=
  (nonsequentialTwoSitePhosphorylation false false (unitRates false false)
    (unitRates_pos false false) unitConc unitConc_nonneg).2.2.2.1

-- A processive kinase adds one active reaction.
example : Fintype.card (ActiveReaction true false) = 21 :=
  (nonsequentialTwoSitePhosphorylation true false (unitRates true false)
    (unitRates_pos true false) unitConc unitConc_nonneg).2.2.2.1

-- A processive phosphatase adds one active reaction.
example : Fintype.card (ActiveReaction false true) = 21 :=
  (nonsequentialTwoSitePhosphorylation false true (unitRates false true)
    (unitRates_pos false true) unitConc unitConc_nonneg).2.2.2.1

-- Two processive enzymes add two active reactions.
example : Fintype.card (ActiveReaction true true) = 22 :=
  (nonsequentialTwoSitePhosphorylation true true (unitRates true true)
    (unitRates_pos true true) unitConc unitConc_nonneg).2.2.2.1

-- At unit rates and concentrations with distributive enzymes, the velocity preserves
-- total substrate, kinase and phosphatase.
example :
    substrateTotal ((network false false).massActionField (unitRates false false) unitConc) = 0 ∧
    kinaseTotal ((network false false).massActionField (unitRates false false) unitConc) = 0 ∧
    phosphataseTotal ((network false false).massActionField (unitRates false false) unitConc) = 0 :=
  (nonsequentialTwoSitePhosphorylation false false (unitRates false false)
    (unitRates_pos false false) unitConc unitConc_nonneg).2.2.2.2.2

-- At unit rates and concentrations with a processive kinase, the velocity preserves
-- total substrate, kinase and phosphatase.
example :
    substrateTotal ((network true false).massActionField (unitRates true false) unitConc) = 0 ∧
    kinaseTotal ((network true false).massActionField (unitRates true false) unitConc) = 0 ∧
    phosphataseTotal ((network true false).massActionField (unitRates true false) unitConc) = 0 :=
  (nonsequentialTwoSitePhosphorylation true false (unitRates true false)
    (unitRates_pos true false) unitConc unitConc_nonneg).2.2.2.2.2

-- At unit rates and concentrations with a processive phosphatase, the velocity preserves
-- total substrate, kinase and phosphatase.
example :
    substrateTotal ((network false true).massActionField (unitRates false true) unitConc) = 0 ∧
    kinaseTotal ((network false true).massActionField (unitRates false true) unitConc) = 0 ∧
    phosphataseTotal ((network false true).massActionField (unitRates false true) unitConc) = 0 :=
  (nonsequentialTwoSitePhosphorylation false true (unitRates false true)
    (unitRates_pos false true) unitConc unitConc_nonneg).2.2.2.2.2

-- At unit rates and concentrations with two processive enzymes, the velocity preserves
-- total substrate, kinase and phosphatase.
example :
    substrateTotal ((network true true).massActionField (unitRates true true) unitConc) = 0 ∧
    kinaseTotal ((network true true).massActionField (unitRates true true) unitConc) = 0 ∧
    phosphataseTotal ((network true true).massActionField (unitRates true true) unitConc) = 0 :=
  (nonsequentialTwoSitePhosphorylation true true (unitRates true true)
    (unitRates_pos true true) unitConc unitConc_nonneg).2.2.2.2.2

-- Association of `es00` consumes one free kinase and one `S00`.
example : reactionSource (Reaction.association .es00) .e = 1 := rfl

example : reactionSource (Reaction.association .es00) .s00 = 1 := rfl

-- Association of `es00` produces the complex `ES00`.
example : reactionProduct (Reaction.association .es00) .es00 = 1 := rfl

/-- Displacement of `es00` association: product minus source complexes. -/
private def assocEs00Disp : Species → ℝ := fun s =>
  ((reactionProduct (Reaction.association .es00) s : ℝ) -
    (reactionSource (Reaction.association .es00) s : ℝ))

/-- The `es00`-association displacement lies in the stoichiometric subspace of
`network true false`. -/
private theorem assocEs00_mem :
    assocEs00Disp ∈ (network true false).stoichiometricSubspace := by
  simp only [ReactionNetwork.stoichiometricSubspace]
  apply Submodule.subset_span
  exact ⟨⟨Reaction.association .es00, trivial⟩, rfl⟩

-- The `es00`-association displacement of `network true false` preserves total
-- substrate, kinase and phosphatase.
example :
    substrateTotal assocEs00Disp = 0 ∧ kinaseTotal assocEs00Disp = 0 ∧
    phosphataseTotal assocEs00Disp = 0 :=
  (nonsequentialTwoSitePhosphorylation true false (unitRates true false)
    (unitRates_pos true false) unitConc unitConc_nonneg).2.2.2.2.1 _ assocEs00_mem

/-- Non-uniform concentrations: a reaction source over a unit background, so `E` and
`S00` sit at two while every other species sits at one. -/
private def variedConc : Species → ℝ := fun s =>
  (reactionSource (Reaction.association .es00) s : ℝ) + 1

/-- Every non-uniform concentration is nonnegative. -/
private theorem variedConc_nonneg : ∀ s, 0 ≤ variedConc s :=
  fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one

-- At unit rates and non-uniform concentrations with two processive enzymes, the
-- velocity preserves total substrate, kinase and phosphatase.
example :
    substrateTotal ((network true true).massActionField (unitRates true true) variedConc) = 0 ∧
    kinaseTotal ((network true true).massActionField (unitRates true true) variedConc) = 0 ∧
    phosphataseTotal ((network true true).massActionField (unitRates true true) variedConc) = 0 :=
  (nonsequentialTwoSitePhosphorylation true true (unitRates true true)
    (unitRates_pos true true) variedConc variedConc_nonneg).2.2.2.2.2

end DomainsTest.Biology.NonsequentialTwoSitePhosphorylation
