/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.MayIndependence

import Mathlib.Tactic

open MathlibExt.GameTheory.SocialChoice.May

local notation "Vote" => Set.Icc (-1 : ℤ) 1

/-- Majority on two voters satisfies all three of May's conditions, through
`eq_majority_iff`. -/
example : IsAnonymous (majority : (Fin 2 → Vote) → Vote) ∧
    IsNeutral (majority : (Fin 2 → Vote) → Vote) ∧
    IsPositivelyResponsive (majority : (Fin 2 → Vote) → Vote) :=
  (eq_majority_iff majority).mp rfl

/-- Plural voting with voter `0` counted twice is neutral and positively responsive but
not anonymous (May's first independence example), on two voters. -/
example : IsNeutral (pluralVoting (0 : Fin 2)) ∧
    IsPositivelyResponsive (pluralVoting (0 : Fin 2)) ∧
    ¬ IsAnonymous (pluralVoting (0 : Fin 2)) :=
  ⟨isNeutral_pluralVoting 0, isPositivelyResponsive_pluralVoting 0,
    not_isAnonymous_pluralVoting (j := 1) (by norm_num)⟩

/-- The two-thirds rule is anonymous and positively responsive but not neutral (May's
second example), on two voters. -/
example : IsAnonymous (twoThirds (Voter := Fin 2)) ∧
    IsPositivelyResponsive (twoThirds (Voter := Fin 2)) ∧
    ¬ IsNeutral (twoThirds (Voter := Fin 2)) :=
  ⟨isAnonymous_twoThirds, isPositivelyResponsive_twoThirds,
    not_isNeutral_twoThirds (i := 0) (j := 1) (by norm_num)⟩

/-- Reversed majority is anonymous and neutral but not positively responsive (May's third
example), already on one voter. -/
example : IsAnonymous (reversedMajority (Voter := Fin 1)) ∧
    IsNeutral (reversedMajority (Voter := Fin 1)) ∧
    ¬ IsPositivelyResponsive (reversedMajority (Voter := Fin 1)) :=
  ⟨isAnonymous_reversedMajority, isNeutral_reversedMajority,
    not_isPositivelyResponsive_reversedMajority⟩

/-- Every indifference-free vote profile of three voters on two alternatives comes from a
strict profile, and majority reads the same decision off either form. -/
example : ∃ P : MathlibExt.GameTheory.SocialChoice.ArrowWanted.Profile (Fin 2) (Fin 3),
    pairVotes P 0 1 = ![⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩] ∧
      majority (pairVotes P 0 1) =
        majority ![⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩] := by
  obtain ⟨P, hP⟩ := exists_pairVotes_eq (a := (0 : Fin 2)) (b := 1) (by norm_num)
    (by intro c; fin_cases c <;> simp)
    ![⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩]
    (by intro i; fin_cases i <;> norm_num)
  exact ⟨P, hP, by rw [hP]⟩

#print axioms isPositivelyResponsive_iff
#print axioms eq_majority_iff
#print axioms isNeutral_pluralVoting
#print axioms isPositivelyResponsive_pluralVoting
#print axioms not_isAnonymous_pluralVoting
#print axioms isAnonymous_twoThirds
#print axioms isPositivelyResponsive_twoThirds
#print axioms not_isNeutral_twoThirds
#print axioms isAnonymous_reversedMajority
#print axioms isNeutral_reversedMajority
#print axioms not_isPositivelyResponsive_reversedMajority
#print axioms pairVotes_ne_zero
#print axioms pairVotes_eq_one_iff
#print axioms pairVotes_eq_neg_one_iff
#print axioms sum_pairVotes
#print axioms majority_pairVotes_eq_one_iff
#print axioms majority_pairVotes_eq_neg_one_iff
#print axioms majority_pairVotes_ne_zero
#print axioms eq_one_iff_majorityPrefers
#print axioms eq_neg_one_iff_majorityPrefers
#print axioms pairVotes_injective
#print axioms exists_pairVotes_eq
