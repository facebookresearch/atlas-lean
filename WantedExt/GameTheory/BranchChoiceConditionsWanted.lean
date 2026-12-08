/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace WantedExt.GameTheory.BranchChoiceConditionsWanted

open Finset

def agentsIn {Contract Agent : Type*} [DecidableEq Agent]
    (agent : Contract → Agent) (Y : Finset Contract) : Finset Agent :=
  Y.image agent

structure BranchChoiceFn {Contract Branch : Type*}
    (X : Finset Contract) (branch : Contract → Branch) (b : Branch) where
  choose : Finset Contract → Finset Contract
  choose_subset : ∀ Y, Y ⊆ X → choose Y ⊆ Y
  choose_branch : ∀ Y, Y ⊆ X → ∀ x ∈ choose Y, branch x = b

structure Predicates {Contract Agent Branch : Type*}
    [DecidableEq Contract] [DecidableEq Agent]
    (X : Finset Contract) (agent : Contract → Agent)
    (branch : Contract → Branch) (b : Branch)
    (C : BranchChoiceFn X branch b) where
  IsSubstitutable : Prop
  IsUnilaterallySubstitutable : Prop
  IsBilaterallySubstitutable : Prop
  SatisfiesLawOfAggregateDemand : Prop
  SatisfiesIRC : Prop
  substitutable_iff : IsSubstitutable ↔
    ∀ (z : Contract), z ∈ X → ∀ (z' : Contract), z' ∈ X →
      ∀ (Y : Finset Contract), Y ⊆ X →
        (z ∉ C.choose (insert z Y) → z ∉ C.choose (insert z (insert z' Y)))
  unilaterallySubstitutable_iff : IsUnilaterallySubstitutable ↔
    ∀ (z : Contract), z ∈ X → ∀ (z' : Contract), z' ∈ X →
      ∀ (Y : Finset Contract), Y ⊆ X → agent z ∉ agentsIn agent Y →
        (z ∉ C.choose (insert z Y) → z ∉ C.choose (insert z (insert z' Y)))
  bilaterallySubstitutable_iff : IsBilaterallySubstitutable ↔
    ∀ (z : Contract), z ∈ X → ∀ (z' : Contract), z' ∈ X →
      ∀ (Y : Finset Contract), Y ⊆ X → agent z ∉ agentsIn agent Y →
        agent z' ∉ agentsIn agent Y →
        (z ∉ C.choose (insert z Y) → z ∉ C.choose (insert z (insert z' Y)))
  lawOfAggregateDemand_iff : SatisfiesLawOfAggregateDemand ↔
    ∀ (Y : Finset Contract), Y ⊆ X → ∀ (Y' : Finset Contract), Y' ⊆ X →
      Y ⊆ Y' → (C.choose Y).card ≤ (C.choose Y').card
  irc_iff : SatisfiesIRC ↔
    ∀ (z : Contract), z ∈ X → ∀ (Y : Finset Contract), Y ⊆ X →
      (z ∉ C.choose (insert z Y) → C.choose Y = C.choose (insert z Y))

/-- **Conditions on branch choice functions in matching with contracts.** Let `X` be a finite
set of contracts, modelled as a `Finset`, each contract `x` naming an agent `agent x` and a
branch `branch x`; write `X_b` for the set of contracts `x` with `branch x = b`, and
`agentsIn agent Y` for the set `i(Y)` of agents named in `Y`. A choice function `C` of a
branch `b` assigns to each offered set `Y ⊆ X` a set `C.choose Y ⊆ Y` of contracts of branch
`b`. Contracts range over `X` and offered sets range over subsets of `X`. The returned
`Predicates` structure characterizes the following five predicates on `C`; it does not assert
that every choice function satisfies them:
- `C` is substitutable if, for all `z, z' ∈ X` and `Y ⊆ X`,
  `z ∉ C.choose (insert z Y)` implies `z ∉ C.choose (insert z (insert z' Y))`.
- `C` is unilaterally substitutable if the same implication holds whenever
  `agent z ∉ agentsIn agent Y`.
- `C` is bilaterally substitutable if the same implication holds whenever both
  `agent z ∉ agentsIn agent Y` and `agent z' ∉ agentsIn agent Y`.
- `C` satisfies the law of aggregate demand if, for all `Y ⊆ Y'` with `Y, Y' ⊆ X`,
  `(C.choose Y).card ≤ (C.choose Y').card`.
- `C` satisfies irrelevance of rejected contracts if, for all `z ∈ X` and `Y ⊆ X`,
  `z ∉ C.choose (insert z Y)` implies `C.choose Y = C.choose (insert z Y)`.
Finiteness of `X` is built into the `Finset` model.

Source: Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities:
Theory", Theoretical Economics 11 (2016), 683–710, Section 2.2, Definitions 1–4, and
footnote 17. -/
def_wanted branchChoiceConditions {Contract Agent Branch : Type*}
    [DecidableEq Contract] [DecidableEq Agent]
    (X : Finset Contract) (agent : Contract → Agent)
    (branch : Contract → Branch) (b : Branch)
    (C : BranchChoiceFn X branch b) : Predicates X agent branch b C

end WantedExt.GameTheory.BranchChoiceConditionsWanted
