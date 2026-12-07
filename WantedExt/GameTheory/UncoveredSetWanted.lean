/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.VotingRules

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers)

/-- Candidate `a` covers `b` if `a` beats `b` by majority and beats every candidate that
`b` beats by majority. -/
def Covers {Alt Voter : Type*} [Fintype Voter] (P : Profile Alt Voter)
    (a b : Alt) : Prop :=
  MajorityPrefers P a b ∧ ∀ c : Alt, MajorityPrefers P b c → MajorityPrefers P a c

/-- The uncovered set consists of the candidates covered by no candidate. -/
def uncoveredSet {Alt Voter : Type*} [Fintype Voter] (P : Profile Alt Voter) : Set Alt :=
  {a | ∀ b : Alt, ¬ Covers P b a}

/-- **The uncovered set of a finite tournament.** For a finite nonempty set of candidates
and an odd finite electorate with strict preferences, the uncovered set is nonempty,
contains every Copeland winner, and each of its members reaches every candidate by a directed
majority path of length at most two (including the zero-length path to itself).

Candidate nonemptiness is explicit because the nonemptiness conclusion requires it.
The strict orders in `Profile` and the odd electorate ensure that pairwise majority is a
tournament. In a tournament, the existing wins-minus-losses `copelandScore` has the same
maximizers as the number of pairwise victories; `winners` includes every tied maximizer.

Sources: N. R. Miller, "A New Solution Set for Tournaments and Majority Voting",
American Journal of Political Science 24(1) (1980); F. Brandt, V. Conitzer, U. Endriss,
J. Lang and A. D. Procaccia (eds.), Handbook of Computational Social Choice,
Cambridge University Press (2016). -/
public theorem_wanted uncoveredSet_properties
    {Alt Voter : Type*} [Fintype Alt] [Nonempty Alt] [DecidableEq Alt] [Fintype Voter]
    (P : Profile Alt Voter) (hOdd : Odd (Fintype.card Voter)) :
    (uncoveredSet P).Nonempty ∧
      (∀ a : Alt, a ∈ winners (copelandScore P) → a ∈ uncoveredSet P) ∧
      (∀ a : Alt, a ∈ uncoveredSet P → ∀ b : Alt,
        a = b ∨ MajorityPrefers P a b ∨
          ∃ c : Alt, MajorityPrefers P a c ∧ MajorityPrefers P c b)

end MathlibExt.GameTheory.SocialChoice
