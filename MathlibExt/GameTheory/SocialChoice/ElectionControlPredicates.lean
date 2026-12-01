/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ElectionControl

/-!
# Budgeted election control in the unique-winner / non-winner model

The eight raw control predicates for adding or deleting candidates or voters,
in the budgeted model of Definitions 7.1 and 7.2 of Faliszewski and Rothe,
*Handbook of Computational Social Choice* (2016), Chapter 7: a move changes at
most `k` candidates or voter occurrences, constructive control asks for the
target as the unique winner afterwards, and destructive control asks for the
target outside the winner set afterwards (a tie does not suffice). That
non-winner goal is this module's destructive variant; the not-unique-winner
variant is not used. The
predicates are raw post-state existence statements with no before-state test,
over a finite winner-set rule that may return no winners; `winnersOn` restricts
both candidate and voter subtypes before applying the rule. Empty moves and
`k = 0` are legal, candidate deletion never removes the target, and voter moves
select distinct voter identities, preserving repeated rankings.

This module is instance-level: it states no algorithm and no polynomial-time
claim. In particular the technical Condorcet deletion-vulnerability result
(bad-rival characterization with an explicit-encoding algorithm and a
polynomial running-time bound) is not supplied here.

## Main results

* `mem_winnersOn_iff`: membership in the restricted winner set.
* `condorcet_no_constructive_candidate_addition_flip`: the landed Condorcet immunity
  theorem, restated for the spoiler-pool predicate: no budgeted candidate
  addition turns a non-unique winner into the unique Condorcet winner.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ElectionControl

open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open scoped BigOperators

/-- A rule on the active candidates and voter occurrences; its output may be empty. -/
abbrev ElectionRule (Alt Voter : Type*) :=
  (C : Finset Alt) → (V : Finset Voter) →
    Profile {a // a ∈ C} {i // i ∈ V} → Finset {a // a ∈ C}

/-- Apply the rule to restricted ballots, then forget the candidate subtype. -/
def winnersOn {Alt Voter : Type*} (rule : ElectionRule Alt Voter) (P : Profile Alt Voter)
    (C : Finset Alt) (V : Finset Voter) : Finset Alt :=
  (rule C V (fun i => restrictOrder (P i.1) C)).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Raw constructive candidate addition: the target `c` is in `C`, the spoiler pool `D`
is disjoint from `C`, and at most `k` spoilers are added to make `c` win alone. -/
def ConstructiveControlByAddingCandidates {Alt Voter : Type*} [DecidableEq Alt]
    (rule : ElectionRule Alt Voter) (P : Profile Alt Voter) (C D : Finset Alt)
    (V : Finset Voter) (c : Alt) (k : ℕ) : Prop :=
  c ∈ C ∧ Disjoint C D ∧ ∃ A ⊆ D, A.card ≤ k ∧ winnersOn rule P (C ∪ A) V = {c}

/-- Raw destructive candidate addition: the target `c` is in `C`, the spoiler pool `D`
is disjoint from `C`, and at most `k` spoilers are added to make `c` lose outright. -/
def DestructiveControlByAddingCandidates {Alt Voter : Type*} [DecidableEq Alt]
    (rule : ElectionRule Alt Voter) (P : Profile Alt Voter) (C D : Finset Alt)
    (V : Finset Voter) (c : Alt) (k : ℕ) : Prop :=
  c ∈ C ∧ Disjoint C D ∧ ∃ A ⊆ D, A.card ≤ k ∧ c ∉ winnersOn rule P (C ∪ A) V

/-- Raw constructive candidate deletion: the target `c` is in `C` and is never deleted;
remove at most `k` rivals to make `c` win alone. -/
def ConstructiveControlByDeletingCandidates {Alt Voter : Type*} [DecidableEq Alt]
    (rule : ElectionRule Alt Voter) (P : Profile Alt Voter) (C : Finset Alt)
    (V : Finset Voter) (c : Alt) (k : ℕ) : Prop :=
  c ∈ C ∧ ∃ A ⊆ C.erase c, A.card ≤ k ∧ winnersOn rule P (C \ A) V = {c}

/-- Raw destructive candidate deletion: the target `c` is in `C` and is never deleted;
remove at most `k` rivals to make `c` lose outright. -/
def DestructiveControlByDeletingCandidates {Alt Voter : Type*} [DecidableEq Alt]
    (rule : ElectionRule Alt Voter) (P : Profile Alt Voter) (C : Finset Alt)
    (V : Finset Voter) (c : Alt) (k : ℕ) : Prop :=
  c ∈ C ∧ ∃ A ⊆ C.erase c, A.card ≤ k ∧ c ∉ winnersOn rule P (C \ A) V

/-- Raw constructive voter addition: the target `c` is in `C`, the reserve `W` is disjoint
from the active voters `V`, and at most `k` reserve occurrences are added to make `c`
win alone. -/
def ConstructiveControlByAddingVoters {Alt Voter : Type*} [DecidableEq Voter]
    (rule : ElectionRule Alt Voter) (P : Profile Alt Voter) (C : Finset Alt)
    (V W : Finset Voter) (c : Alt) (k : ℕ) : Prop :=
  c ∈ C ∧ Disjoint V W ∧ ∃ A ⊆ W, A.card ≤ k ∧ winnersOn rule P C (V ∪ A) = {c}

/-- Raw destructive voter addition: the target `c` is in `C`, the reserve `W` is disjoint
from the active voters `V`, and at most `k` reserve occurrences are added to exclude `c`. -/
def DestructiveControlByAddingVoters {Alt Voter : Type*} [DecidableEq Voter]
    (rule : ElectionRule Alt Voter) (P : Profile Alt Voter) (C : Finset Alt)
    (V W : Finset Voter) (c : Alt) (k : ℕ) : Prop :=
  c ∈ C ∧ Disjoint V W ∧ ∃ A ⊆ W, A.card ≤ k ∧ c ∉ winnersOn rule P C (V ∪ A)

/-- Raw constructive voter deletion: the target `c` is in `C`; remove at most `k`
occurrences to make `c` win alone. -/
def ConstructiveControlByDeletingVoters {Alt Voter : Type*} [DecidableEq Voter]
    (rule : ElectionRule Alt Voter) (P : Profile Alt Voter) (C : Finset Alt)
    (V : Finset Voter) (c : Alt) (k : ℕ) : Prop :=
  c ∈ C ∧ ∃ A ⊆ V, A.card ≤ k ∧ winnersOn rule P C (V \ A) = {c}

/-- Raw destructive voter deletion: the target `c` is in `C`; remove at most `k`
occurrences to make `c` lose outright. -/
def DestructiveControlByDeletingVoters {Alt Voter : Type*} [DecidableEq Voter]
    (rule : ElectionRule Alt Voter) (P : Profile Alt Voter) (C : Finset Alt)
    (V : Finset Voter) (c : Alt) (k : ℕ) : Prop :=
  c ∈ C ∧ ∃ A ⊆ V, A.card ≤ k ∧ c ∉ winnersOn rule P C (V \ A)

/-- Plurality elects all candidates with the maximal number of first-place votes. -/
noncomputable def pluralityRule {Alt Voter : Type*} [DecidableEq Alt] : ElectionRule Alt Voter :=
  fun _ _ P => winners (scoringScore (fun r => if r = 0 then 1 else 0) P)

/-- Condorcet voting elects the strict pairwise winner if one exists. -/
noncomputable def condorcetRule {Alt Voter : Type*} [DecidableEq Alt] : ElectionRule Alt Voter :=
  fun _ _ P => by
    classical
    exact Finset.univ.filter (IsCondorcetWinner P)

/-- A candidate of `C` is in the restricted winner set exactly when its subtype
copy is a winner of the restricted profile. -/
theorem mem_winnersOn_iff {Alt Voter : Type*} (R : ElectionRule Alt Voter)
    (P : Profile Alt Voter) (C : Finset Alt) (V : Finset Voter) (a : {a // a ∈ C}) :
    a.1 ∈ winnersOn R P C V ↔ a ∈ R C V (fun i => restrictOrder (P i.1) C) := by
  rw [winnersOn, Finset.mem_map]
  constructor
  · rintro ⟨a', ha', hval⟩
    have h : a' = a := Subtype.ext hval
    rwa [h] at ha'
  · intro h
    exact ⟨a, h, rfl⟩

/-- The subtype over `univ` has the same card as the voter type. -/
private theorem card_subtype_mem_univ {Voter : Type*} [Fintype Voter] :
    Fintype.card {i // i ∈ (Finset.univ : Finset Voter)} = Fintype.card Voter :=
  Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun j => ⟨j, Finset.mem_univ j⟩
      left_inv := fun _i => Subtype.ext rfl
      right_inv := fun _j => rfl }

/-- Pairwise majority is unaffected by viewing voters as a subtype over `univ`. -/
private theorem majorityPrefers_subtype_univ_iff {Alt Voter : Type*} [Fintype Voter]
    (P : Profile Alt Voter) (S : Finset Alt) (a b : {x // x ∈ S}) :
    CondorcetCycle.MajorityPrefers
        (fun i : {i // i ∈ (Finset.univ : Finset Voter)} => restrictOrder (P i.1) S)
        a b ↔
      CondorcetCycle.MajorityPrefers (restrictProfile P S) a b := by
  have hsupp : (CondorcetCycle.supporters
      (fun i : {i // i ∈ (Finset.univ : Finset Voter)} => restrictOrder (P i.1) S)
      a b).card =
      (CondorcetCycle.supporters (restrictProfile P S) a b).card := by
    unfold CondorcetCycle.supporters
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i1 _ i2 _ heq
      exact Subtype.ext heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j, Finset.mem_univ j⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
  unfold CondorcetCycle.MajorityPrefers
  rw [card_subtype_mem_univ, hsupp]

/-- Being a Condorcet winner is unaffected by viewing voters as a subtype over `univ`. -/
private theorem isCondorcetWinner_subtype_univ_iff {Alt Voter : Type*} [Fintype Voter]
    (P : Profile Alt Voter) (S : Finset Alt) (a : {x // x ∈ S}) :
    IsCondorcetWinner
        (fun i : {i // i ∈ (Finset.univ : Finset Voter)} => restrictOrder (P i.1) S)
        a ↔
      IsCondorcetWinner (restrictProfile P S) a := by
  constructor
  · intro h b hb
    exact (majorityPrefers_subtype_univ_iff P S a b).mp (h b hb)
  · intro h b hb
    exact (majorityPrefers_subtype_univ_iff P S a b).mpr (h b hb)

/-- There is at most one Condorcet winner. -/
private theorem isCondorcetWinner_unique {A Voter : Type*} [Finite A] [Fintype Voter]
    (Q : Profile A Voter) {a d : A}
    (ha : IsCondorcetWinner Q a) (hd : IsCondorcetWinner Q d) : a = d := by
  classical
  let := Fintype.ofFinite A
  by_contra hne
  have h1 : CondorcetCycle.MajorityPrefers Q a d := ha d (Ne.symm hne)
  have h2 : CondorcetCycle.MajorityPrefers Q d a := hd a hne
  rw [majorityPrefers_iff_netPreference_pos] at h1 h2
  have hanti := netPreference_antisymm Q d a
  omega

/-- A singleton restricted winner set yields the Condorcet winner on the subtype profile. -/
private theorem isCondorcetWinner_of_winnersOn_eq {Alt Voter : Type*} [DecidableEq Alt]
    [Fintype Voter] (P : Profile Alt Voter) (S : Finset Alt) (c : Alt) (hc : c ∈ S)
    (hwin : winnersOn condorcetRule P S Finset.univ = {c}) :
    IsCondorcetWinner
        (fun i : {i // i ∈ (Finset.univ : Finset Voter)} => restrictOrder (P i.1) S)
        ⟨c, hc⟩ := by
  have hmem : c ∈ winnersOn condorcetRule P S Finset.univ := by simp [hwin]
  have hmem' := (mem_winnersOn_iff condorcetRule P S Finset.univ ⟨c, hc⟩).mp hmem
  simp only [condorcetRule, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
  exact hmem'

/-- A Condorcet winner on the subtype profile yields a singleton restricted winner set. -/
private theorem winnersOn_eq_of_isCondorcetWinner {Alt Voter : Type*} [DecidableEq Alt]
    [Fintype Voter] (P : Profile Alt Voter) (S : Finset Alt) (c : Alt) (hc : c ∈ S)
    (h : IsCondorcetWinner
      (fun i : {i // i ∈ (Finset.univ : Finset Voter)} => restrictOrder (P i.1) S)
      ⟨c, hc⟩) :
    winnersOn condorcetRule P S Finset.univ = {c} := by
  have hrule : condorcetRule S Finset.univ
      (fun i : {i // i ∈ (Finset.univ : Finset Voter)} => restrictOrder (P i.1) S) =
      {⟨c, hc⟩} := by
    unfold condorcetRule
    rw [Finset.ext_iff]
    intro d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hd
      exact (isCondorcetWinner_unique _ h hd).symm
    · rintro rfl
      exact h
  unfold winnersOn
  rw [hrule, Finset.map_singleton]
  rfl

/-- The landed Condorcet immunity theorem covers every disjoint spoiler pool:
no budgeted candidate addition makes a candidate the unique Condorcet winner if
it was not already one. -/
theorem condorcet_no_constructive_candidate_addition_flip {Alt Voter : Type*}
    [Finite Alt] [DecidableEq Alt] [Fintype Voter]
    (P : Profile Alt Voter) (C D : Finset Alt) (c : Alt) (k : ℕ) :
    ¬ (winnersOn condorcetRule P C Finset.univ ≠ {c} ∧
      ConstructiveControlByAddingCandidates condorcetRule P C D Finset.univ c k) := by
  have : Fintype Alt := Fintype.ofFinite Alt
  rintro ⟨hneq, hc, hdisj, A, hAD, hcard, hwin⟩
  have hcan : CanControlByAddingCandidates P C c k := by
    refine ⟨hc, C ∪ A, Finset.subset_union_left, ?_, ?_, ?_⟩
    · have hle := Finset.card_union_le C A
      omega
    · intro hcon
      apply hneq
      have hcon' := (isCondorcetWinner_subtype_univ_iff P C ⟨c, hc⟩).mpr hcon
      exact winnersOn_eq_of_isCondorcetWinner P C c hc hcon'
    · have hcon' := isCondorcetWinner_of_winnersOn_eq P (C ∪ A) c
        (Finset.subset_union_left hc) hwin
      exact (isCondorcetWinner_subtype_univ_iff P (C ∪ A)
        ⟨c, Finset.subset_union_left hc⟩).mp hcon'
  exact (not_canControlByAddingCandidates P C c k) hcan

end MathlibExt.GameTheory.SocialChoice.ElectionControl
