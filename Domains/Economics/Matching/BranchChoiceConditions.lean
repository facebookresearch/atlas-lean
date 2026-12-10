/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card

/-!
# Conditions on branch choice functions in matching with contracts

Kominers and Sönmez's conditions on the choice function of one branch in matching with contracts:
substitutability, unilateral and bilateral substitutability, the law of aggregate demand and
irrelevance of rejected contracts. Contracts range over a finite set `X`, each naming an agent
and a branch.

Source: Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory",
Theoretical Economics 11 (2016), 683–710, Section 2.2, Definitions 1–4, and footnote 17.
-/

@[expose] public section

namespace Domains.Economics.Matching.BranchChoiceConditions

open Finset

variable {Contract Agent Branch : Type*}

/-- **Agents named in a set of contracts.** The set `i(Y)` of the agents `agent y` of the
contracts `y ∈ Y`. -/
def agentsIn [DecidableEq Agent] (agent : Contract → Agent) (Y : Finset Contract) :
    Finset Agent :=
  Y.image agent

/-- **Choice function of a branch.** For a finite set `X` of contracts and a branch `b`, a map
`choose` that assigns to each offered set `Y ⊆ X` a subset `choose Y ⊆ Y` all of whose contracts
name the branch `b`. -/
structure BranchChoiceFn (X : Finset Contract) (branch : Contract → Branch) (b : Branch) where
  /-- The contracts chosen from an offered set. -/
  choose : Finset Contract → Finset Contract
  /-- The chosen contracts are offered. -/
  choose_subset : ∀ Y, Y ⊆ X → choose Y ⊆ Y
  /-- The chosen contracts name the branch `b`. -/
  choose_branch : ∀ Y, Y ⊆ X → ∀ x ∈ choose Y, branch x = b

variable [DecidableEq Contract] {X : Finset Contract} {branch : Contract → Branch} {b : Branch}

/-- **Substitutable branch choice function.** For all `z, z' ∈ X` and `Y ⊆ X`, if `z` is not
chosen from `Y ∪ {z}`, then `z` is not chosen from `Y ∪ {z, z'}`. -/
def IsSubstitutable (C : BranchChoiceFn X branch b) : Prop :=
  ∀ z ∈ X, ∀ z' ∈ X, ∀ Y ⊆ X,
    z ∉ C.choose (insert z Y) → z ∉ C.choose (insert z (insert z' Y))

/-- **Unilaterally substitutable branch choice function.** For all `z, z' ∈ X` and `Y ⊆ X`
such that the agent of `z` is named in no contract of `Y`, if `z` is not chosen from `Y ∪ {z}`,
then `z` is not chosen from `Y ∪ {z, z'}`. -/
def IsUnilaterallySubstitutable [DecidableEq Agent] (agent : Contract → Agent)
    (C : BranchChoiceFn X branch b) : Prop :=
  ∀ z ∈ X, ∀ z' ∈ X, ∀ Y ⊆ X, agent z ∉ agentsIn agent Y →
    z ∉ C.choose (insert z Y) → z ∉ C.choose (insert z (insert z' Y))

/-- **Bilaterally substitutable branch choice function.** For all `z, z' ∈ X` and `Y ⊆ X`
such that neither the agent of `z` nor the agent of `z'` is named in a contract of `Y`, if `z`
is not chosen from `Y ∪ {z}`, then `z` is not chosen from `Y ∪ {z, z'}`. -/
def IsBilaterallySubstitutable [DecidableEq Agent] (agent : Contract → Agent)
    (C : BranchChoiceFn X branch b) : Prop :=
  ∀ z ∈ X, ∀ z' ∈ X, ∀ Y ⊆ X, agent z ∉ agentsIn agent Y → agent z' ∉ agentsIn agent Y →
    z ∉ C.choose (insert z Y) → z ∉ C.choose (insert z (insert z' Y))

/-- **Law of aggregate demand for a branch choice function.** For all `Y ⊆ Y' ⊆ X`, at most as
many contracts are chosen from `Y` as from `Y'`. -/
def SatisfiesLawOfAggregateDemand (C : BranchChoiceFn X branch b) : Prop :=
  ∀ Y ⊆ X, ∀ Y' ⊆ X, Y ⊆ Y' → (C.choose Y).card ≤ (C.choose Y').card

/-- **Irrelevance of rejected contracts for a branch choice function.** For all `z ∈ X` and
`Y ⊆ X`, if `z` is not chosen from `Y ∪ {z}`, then the same contracts are chosen from `Y` as
from `Y ∪ {z}`. -/
def SatisfiesIRC (C : BranchChoiceFn X branch b) : Prop :=
  ∀ z ∈ X, ∀ Y ⊆ X, z ∉ C.choose (insert z Y) → C.choose Y = C.choose (insert z Y)

end Domains.Economics.Matching.BranchChoiceConditions
