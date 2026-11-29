/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ElectionControlPredicates
public import MathlibExtTest.GameTheory.SocialChoice.ElectionControl

/-! # Election control predicates: susceptibility bindings

The landed spoiler example `t3_plurality_spoiler` of the election-control test
file is a constructive candidate-addition flip and, reversed, a destructive
candidate-deletion flip for the budgeted predicates at budget one (instance
level, not a running-time result). The landed Condorcet cycle is susceptible
to constructive candidate deletion with budget one.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.ElectionControl

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ElectionControl
open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open scoped BigOperators
open MathlibExtTest.GameTheory.SocialChoice.ElectionControl
  (plurP pluralityScore t3_plurality_spoiler)

private def fullEquiv (α : Type*) [Fintype α] :
    {a // a ∈ (Finset.univ : Finset α)} ≃ α where
  toFun := Subtype.val
  invFun a := ⟨a, Finset.mem_univ a⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem rankAbove_restrict_univ {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    (r : MathlibExt.Order.StrictTotalOrder Alt) (a : {a // a ∈ (Finset.univ : Finset Alt)}) :
    rankAbove (restrictOrder r Finset.univ) a = rankAbove r a.1 := by
  unfold rankAbove
  apply Finset.card_bijective (fullEquiv Alt) (fullEquiv Alt).bijective
  intro b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem pluralityScore_restrict_voters_univ {Alt Voter : Type*}
    [Fintype Voter] [DecidableEq Alt] (P : Profile Alt Voter) (C : Finset Alt)
    (a : {a // a ∈ C}) :
    pluralityScore (fun i : {i // i ∈ (Finset.univ : Finset Voter)} =>
      restrictOrder (P i.1) C) a = pluralityScore (restrictProfile P C) a := by
  unfold pluralityScore scoringScore
  exact Equiv.sum_comp (fullEquiv Voter) fun i : Voter =>
    (if rankAbove (restrictOrder (P i) C) a = 0 then 1 else 0 : ℤ)

private theorem mem_pluralityOn_iff {Alt Voter : Type*} [Fintype Voter] [DecidableEq Alt]
    (P : Profile Alt Voter) (C : Finset Alt) (a : {a // a ∈ C}) :
    a.1 ∈ winnersOn pluralityRule P C Finset.univ ↔
      a ∈ winners (pluralityScore (restrictProfile P C)) := by
  rw [mem_winnersOn_iff]
  change a ∈ winners (pluralityScore _) ↔ a ∈ winners (pluralityScore _)
  rw [funext (pluralityScore_restrict_voters_univ P C)]

private theorem pluralityScore_restrict_univ {Alt Voter : Type*}
    [Fintype Alt] [Fintype Voter] [DecidableEq Alt] (P : Profile Alt Voter)
    (a : {a // a ∈ (Finset.univ : Finset Alt)}) :
    pluralityScore (restrictProfile P Finset.univ) a = pluralityScore P a.1 := by
  simp only [pluralityScore, scoringScore, restrictProfile, rankAbove_restrict_univ]

private theorem pluralityOn_univ_univ {Alt Voter : Type*}
    [Fintype Alt] [Fintype Voter] [DecidableEq Alt] (P : Profile Alt Voter) :
    winnersOn pluralityRule P Finset.univ Finset.univ = winners (pluralityScore P) := by
  ext a
  rw [mem_pluralityOn_iff P Finset.univ ⟨a, Finset.mem_univ a⟩]
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, pluralityScore_restrict_univ]
  exact ⟨fun h b => h ⟨b, Finset.mem_univ b⟩, fun h b => h b.1⟩

private theorem plurality_spoiler_restricted_not_mem :
    0 ∉ winnersOn pluralityRule plurP {0, 1} Finset.univ := by
  let C : Finset (Fin 3) := {0, 1}
  let a : {a // a ∈ C} := ⟨0, by decide⟩
  let b : {a // a ∈ C} := ⟨1, by decide⟩
  change a.1 ∉ winnersOn pluralityRule plurP C Finset.univ
  rw [mem_pluralityOn_iff]
  intro ha
  have hle : pluralityScore (restrictProfile plurP C) b ≤
      pluralityScore (restrictProfile plurP C) a := (Finset.mem_filter.mp ha).2 b
  change pluralityScore (restrictProfile plurP {0, 1}) ⟨1, by decide⟩ ≤
    pluralityScore (restrictProfile plurP {0, 1}) ⟨0, by decide⟩ at hle
  rw [t3_plurality_spoiler.2.1, t3_plurality_spoiler.2.2] at hle
  exact (by decide : ¬ (5 : ℤ) ≤ 4) hle

/-- The existing spoiler example gives a constructive addition flip, not a runtime result. -/
theorem plurality_spoiler_constructive_addition :
    winnersOn pluralityRule plurP {0, 1} Finset.univ ≠ {0} ∧
      ConstructiveControlByAddingCandidates pluralityRule plurP {0, 1} {2} Finset.univ 0 1 := by
  refine ⟨?_, by decide, by decide, {2}, by decide, by decide, ?_⟩
  · intro h
    exact plurality_spoiler_restricted_not_mem (h.symm ▸ Finset.mem_singleton_self 0)
  · have h : ({0, 1} : Finset (Fin 3)) ∪ {2} = Finset.univ := by decide
    rw [h, pluralityOn_univ_univ]
    exact t3_plurality_spoiler.1

/-- The same example, reversed, gives a destructive deletion flip with outright defeat. -/
theorem plurality_spoiler_destructive_deletion :
    0 ∈ winnersOn pluralityRule plurP Finset.univ Finset.univ ∧
      DestructiveControlByDeletingCandidates pluralityRule plurP Finset.univ Finset.univ 0 1 := by
  refine ⟨?_, by decide, {2}, by decide, by decide, ?_⟩
  · rw [pluralityOn_univ_univ, t3_plurality_spoiler.1]
    exact Finset.mem_singleton_self 0
  · have h : (Finset.univ : Finset (Fin 3)) \ {2} = {0, 1} := by decide
    rw [h]
    exact plurality_spoiler_restricted_not_mem

private theorem mem_condorcetOn_iff {Alt Voter : Type*} [DecidableEq Alt] [Fintype Voter]
    (P : Profile Alt Voter) (C : Finset Alt) (a : {a // a ∈ C}) :
    a.1 ∈ winnersOn condorcetRule P C Finset.univ ↔
      IsCondorcetWinner (restrictProfile P C) a := by
  classical
  rw [mem_winnersOn_iff]
  simp only [condorcetRule, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold IsCondorcetWinner
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro _
  unfold CondorcetCycle.MajorityPrefers CondorcetCycle.supporters
  rw [Fintype.card_congr (fullEquiv Voter)]
  have hc : (Finset.univ.filter (fun i : {i // i ∈ (Finset.univ : Finset Voter)} =>
      (restrictOrder (P i.1) C).lt a b)).card =
      (Finset.univ.filter (fun i : Voter => (restrictProfile P C i).lt a b)).card := by
    apply Finset.card_bijective (fullEquiv Voter) (fullEquiv Voter).bijective
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rfl
  rw [hc]

private theorem condorcet_unique {Alt Voter : Type*} [Fintype Alt] [DecidableEq Alt]
    [Fintype Voter] (P : Profile Alt Voter) {a b : Alt}
    (ha : IsCondorcetWinner P a) (hb : IsCondorcetWinner P b) : a = b := by
  by_contra hne
  have hab := (majorityPrefers_iff_netPreference_pos P a b).mp (ha b (Ne.symm hne))
  have hba := (majorityPrefers_iff_netPreference_pos P b a).mp (hb a hne)
  unfold netPreference at hab hba
  omega

private theorem condorcetOn_eq_singleton_iff {Alt Voter : Type*}
    [DecidableEq Alt] [Fintype Voter] (P : Profile Alt Voter) (C : Finset Alt)
    (a : {a // a ∈ C}) :
    winnersOn condorcetRule P C Finset.univ = {a.1} ↔
      IsCondorcetWinner (restrictProfile P C) a := by
  constructor
  · intro h
    apply (mem_condorcetOn_iff P C a).mp
    rw [h]
    exact Finset.mem_singleton_self _
  · intro ha
    ext b
    constructor
    · intro hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hb
      exact Finset.mem_singleton.mpr (congrArg Subtype.val
        (condorcet_unique _ ((mem_condorcetOn_iff P C d).mp
          (Finset.mem_map.mpr ⟨d, hd, rfl⟩)) ha))
    · intro hb
      rw [Finset.mem_singleton.mp hb]
      exact (mem_condorcetOn_iff P C a).mpr ha

/-- Bind the existing Condorcet cycle to constructive deletion with budget one. -/
theorem condorcet_constructive_deletion_susceptible :
    ∃ P : Profile (Fin 3) (Fin 3), ∃ c : Fin 3,
      winnersOn condorcetRule P Finset.univ Finset.univ ≠ {c} ∧
        ConstructiveControlByDeletingCandidates condorcetRule P Finset.univ Finset.univ c 1 := by
  obtain ⟨P, c, S, hS, hNot, hWin, hCard⟩ := exists_controlByDeletingCandidates
  have hc : c ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ c
  refine ⟨P, c, ?_, hc, Finset.univ \ S, ?_, ?_, ?_⟩
  · intro h
    have hw := (condorcetOn_eq_singleton_iff P Finset.univ ⟨c, hc⟩).mp h
    apply hNot
    intro b hne
    exact hw ⟨b, Finset.mem_univ b⟩ (fun h => hne (congrArg Subtype.val h))
  · intro a ha
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hS),
      Finset.mem_univ a⟩
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCard]
  · have h : (Finset.univ : Finset (Fin 3)) \ (Finset.univ \ S) = S := by simp
    rw [h]
    exact (condorcetOn_eq_singleton_iff P S ⟨c, hS⟩).mpr hWin

end MathlibExtTest.GameTheory.SocialChoice.ElectionControl

#print axioms MathlibExt.GameTheory.SocialChoice.ElectionControl.mem_winnersOn_iff
#print axioms
  MathlibExt.GameTheory.SocialChoice.ElectionControl.condorcet_no_constructive_addition_flip
