/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Lean.Data.Json.FromToJson.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

/-!
# An approval committee election with empty core

Source: Epoch `committee-election`, `full_problem`, ordinal 6 in the frozen
`open_problems_data.zip` archive. The original prompt and its JSON interface
are retained in `Source.txt`.
-/

@[expose] public section

namespace MathlibExt.SocialChoice.ApprovalCommitteeEmptyCoreWanted

/-- One distinct approval set and its number of individual voters. -/
structure Ballot where
  /-- Candidate labels approved by these voters. -/
  approve : List Nat
  /-- The number of voters with this approval set. -/
  count : Nat

/-- The three fields of the source election instance. -/
structure Election where
  /-- The required committee cardinality. -/
  k : Nat
  /-- Candidates have labels `1, ..., m`. -/
  m : Nat
  /-- One entry per distinct approval set. -/
  ballots : List Ballot

/-- Expand each counted approval set into one entry per individual voter. -/
def Election.expandedBallots (e : Election) : List (List Nat) :=
  e.ballots.flatMap fun b => List.replicate b.count b.approve

/-- The total number of individual voters. -/
def Election.voterCount (e : Election) : Nat := e.expandedBallots.length

/-- The source bounds, positive multiplicities, and distinct grouped approval sets. -/
def Election.WellFormed (e : Election) : Prop :=
  1 ≤ e.k ∧ e.k < e.m ∧ e.ballots ≠ [] ∧
    (∀ b ∈ e.ballots, 0 < b.count ∧ b.approve.Nodup ∧
      ∀ c ∈ b.approve, 1 ≤ c ∧ c ≤ e.m) ∧
    e.ballots.Pairwise fun b₁ b₂ => b₁.approve.toFinset ≠ b₂.approve.toFinset

/-- An individual voter coalition and any candidate proposal block a committee. -/
def Election.Blocks (e : Election) (W : Finset Nat)
    (S : Finset (Fin e.voterCount)) (T : Finset Nat) : Prop :=
  S.Nonempty ∧ T ⊆ Finset.Icc 1 e.m ∧
    (T.card : ℚ) / e.k ≤ (S.card : ℚ) / e.voterCount ∧
    ∀ i ∈ S, ((e.expandedBallots[i]).toFinset ∩ W).card <
      ((e.expandedBallots[i]).toFinset ∩ T).card

/-- The source JSON object, using the original candidate labels and counted ballots. -/
def Election.submissionJson (e : Election) : Lean.Json :=
  Lean.Json.mkObj [
    ("k", Lean.toJson e.k),
    ("m", Lean.toJson e.m),
    ("ballots", Lean.Json.arr (e.ballots.map fun b =>
      Lean.Json.mkObj [("approve", Lean.toJson b.approve),
        ("count", Lean.toJson b.count)]).toArray)]

/-- Construct one admissible election whose every size-`k` committee is blocked,
together with JSON file contents encoding that same election. -/
def approvalCommitteeEmptyCoreConstruction : Prop :=
  ∃ (e : Election) (contents : String), e.WellFormed ∧
    (∀ W : Finset Nat, W ⊆ Finset.Icc 1 e.m → W.card = e.k →
      ∃ (S : Finset (Fin e.voterCount)) (T : Finset Nat), e.Blocks W S T) ∧
    Lean.Json.parse contents = .ok e.submissionJson

/--
Resolved false: The registered target is externally resolved. Repo target asserts an election (1
<= k < m, distinct counted ballots) where every exactly-k committee W is blocked by nonempty S
and T subset [m] with |T|/k <= |S|/n and strict per-voter improvement, plus a JSON string. The
paper uses committees of size exactly k, k in [m-1], blocking iff |S| >= (n/k)|T| and u_i(T) >=
u_i(W)+1, i.e. identical. Core existence makes the mathematical conjunct false, so the target is
refuted. This records only the registered targets as externally resolved. Retained companion
definitions are not promoted to proved or wanted assertions; no external proof was replayed or
imported by this migration. Source: P. Becker, M. Greger, D. Peters, "Existence of the Core in
Approval-Based Committee Elections", arXiv:2609.11912 (v1 2026-09-10, v2 2026-11-03): the core
is always non-empty (Hare quota), via core+ and the harmonic entropy rule,
https://arxiv.org/abs/2609.11912. Moved from
`OpenConjectures/SocialChoice/ApprovalCommitteeEmptyCore`.
-/
public theorem_wanted approvalCommitteeEmptyCoreConstruction_refuted : ¬ approvalCommitteeEmptyCoreConstruction

end MathlibExt.SocialChoice.ApprovalCommitteeEmptyCoreWanted
