/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.EqualSharesCompletion
import MathlibExt.GameTheory.SocialChoice.EqualSharesBreakpoints
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Exact regressions for the cap, a binding two-seat quota, and completion. -/

namespace MathlibExtTest.GameTheory.EqualSharesEJR

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
open scoped BigOperators

-- Equal splitting is not a fixed 1/2 charge. One supporter can pay only
-- 1/4, so the true cap is 3/4; it is the least exact cap, not 1.
private def cappedBallots (_ : Fin 2) : Finset Unit := {()}
private noncomputable def cappedBalances (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 1

private theorem capped_price : IsMESPrice cappedBallots cappedBalances () (3 / 4) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · norm_num [cappedBallots, cappedBalances, Fin.sum_univ_two, min_def]
  · intro r hr
    have hs := hr.2
    norm_num [cappedBallots, cappedBalances, Fin.sum_univ_two] at hs
    linarith only [hs, min_le_left (1 / 4 : ℝ) r, min_le_right (1 : ℝ) r]

example : ∃ t ∈ mesBreakpoints cappedBallots cappedBalances (), t < 3 / 4 ∧
    (Finset.univ.filter (fun i : Fin 2 => t < cappedBalances i)).Nonempty ∧
    (3 / 4 : ℝ) = (1 - ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => cappedBalances i ≤ t),
      cappedBalances i) / (Finset.univ.filter (fun i : Fin 2 => t < cappedBalances i)).card := by
  have hb (i : Fin 2) : 0 ≤ cappedBalances i := by
    fin_cases i <;> norm_num [cappedBalances]
  simpa only [cappedBallots, Finset.mem_singleton, and_true, true_and] using
    capped_price.exists_breakpoint hb

private noncomputable def plateauBalances (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 3 / 4

-- The total balance is exactly one. Using the least cap itself as the
-- breakpoint would incorrectly count both supporters as exhausted.
example :
    (∀ r : ℝ, 3 / 4 ≤ r →
      (∑ i, min (plateauBalances i) r) = 1) ∧
    IsMESPrice cappedBallots plateauBalances () (3 / 4) ∧
    IsGreatest {t : ℝ | t ∈ mesBreakpoints cappedBallots plateauBalances () ∧ t < 3 / 4} (1 / 4) ∧
    ∃ t ∈ mesBreakpoints cappedBallots plateauBalances (),
      t = 1 / 4 ∧ (Finset.univ.filter (fun i : Fin 2 => t < plateauBalances i)).card = 1 := by
  classical
  have hflat (r : ℝ) (hr : 3 / 4 ≤ r) : ∑ i, min (plateauBalances i) r = 1 := by
    have hsmall : 1 / 4 ≤ r := by linarith
    norm_num [plateauBalances, Fin.sum_univ_two, min_eq_left hr, min_eq_left hsmall]
  have hprice : IsMESPrice cappedBallots plateauBalances () (3 / 4) := by
    refine ⟨⟨by norm_num, ?_⟩, ?_⟩
    · simpa only [cappedBallots, Finset.mem_singleton, ite_true] using hflat (3 / 4) le_rfl
    · intro r hr
      have hs := hr.2
      norm_num [cappedBallots, plateauBalances, Fin.sum_univ_two] at hs
      linarith only [hs, min_le_left (1 / 4 : ℝ) r, min_le_right (3 / 4 : ℝ) r]
  have hb (i : Fin 2) : 0 ≤ plateauBalances i := by
    fin_cases i <;> norm_num [plateauBalances]
  have hcases {t : ℝ} (ht : t ∈ mesBreakpoints cappedBallots plateauBalances ()) (hlt : t < 3 / 4) :
      t = 0 ∨ t = 1 / 4 := by
    rw [mesBreakpoints] at ht
    rcases Finset.mem_insert.mp ht with h0 | ht
    · exact .inl h0
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      fin_cases i
      · right
        norm_num [plateauBalances]
      · norm_num [plateauBalances] at hlt
  obtain ⟨t, ht, hlt, _, hformula⟩ := hprice.exists_breakpoint hb
  have hquarter : t = 1 / 4 := by
    rcases hcases ht hlt with h0 | hq
    · subst t
      have hL : (Finset.univ.filter (fun i : Fin 2 => () ∈ cappedBallots i ∧
          plateauBalances i ≤ 0)) = ∅ := by
        ext i
        fin_cases i <;> norm_num [cappedBallots, plateauBalances]
      have hU : (Finset.univ.filter (fun i : Fin 2 => () ∈ cappedBallots i ∧
          0 < plateauBalances i)) = Finset.univ := by
        ext i
        fin_cases i <;> norm_num [cappedBallots, plateauBalances]
      rw [hL, hU] at hformula
      norm_num at hformula
    · exact hq
  have hcount : (Finset.univ.filter (fun i : Fin 2 => t < plateauBalances i)).card = 1 := by
    have he : (Finset.univ.filter (fun i : Fin 2 => t < plateauBalances i)) = {1} := by
      ext i
      fin_cases i <;> norm_num [hquarter, plateauBalances]
    simp [he]
  refine ⟨hflat, hprice, ⟨⟨hquarter ▸ ht, by norm_num⟩, ?_⟩, t, ht, hquarter, hcount⟩
  intro u hu
  rcases hcases hu.1 hu.2 with h0 | hq
  · norm_num [h0]
  · rw [hq]

private def ballots (i : Fin 3) : Finset (Fin 4) := if i = 2 then ∅ else {0, 1}
private noncomputable def middle (i : Fin 3) : ℝ := if i = 2 then 1 else 1 / 2
private noncomputable def last (i : Fin 3) : ℝ := if i = 2 then 1 else 0

private theorem two_supported {b : Fin 3 → ℝ} (c : Fin 4)
    (h : IsMESAffordable ballots b c) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl
  · norm_num [IsMESAffordable, ballots, Fin.sum_univ_succ] at h
  · norm_num [IsMESAffordable, ballots, Fin.sum_univ_succ] at h

private theorem two_price (c : Fin 4) (hc : c = 0 ∨ c = 1) (b : Fin 3 → ℝ)
    (hb0 : 1 / 2 ≤ b 0) (hb1 : 1 / 2 ≤ b 1) : IsMESPrice ballots b c (1 / 2) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rcases hc with rfl | rfl <;>
      norm_num [ballots, Fin.sum_univ_succ, min_eq_right hb0, min_eq_right hb1]
  · intro r hr
    have he := hr.2
    rcases hc with rfl | rfl <;>
      norm_num [ballots, Fin.sum_univ_succ] at he <;>
      linarith only [he, min_le_right (b 0) r, min_le_right (b 1) r]

private theorem two_step (c : Fin 4) (hc : c = 0 ∨ c = 1) (W : Finset (Fin 4))
    (hW : c ∉ W) (b : Fin 3 → ℝ) (hb0 : 1 / 2 ≤ b 0) (hb1 : 1 / 2 ≤ b 1) :
    IsMESStep ballots W b c (1 / 2) := by
  refine ⟨hW, ?_, two_price c hc b hb0 hb1, ?_⟩
  · rcases hc with rfl | rfl <;> norm_num [IsMESAffordable, ballots, Fin.sum_univ_succ] <;>
      linarith only [hb0, hb1]
  · intro d _ hd r hr
    exact (two_price d (two_supported d hd) b hb0 hb1).2 hr.1

private theorem at_middle : IsMESRun ballots 3 {0} middle := by
  have hi : IsMESRun ballots 3 ∅ (fun _ => 1) := by
    convert IsMESRun.initial (A := ballots) (k := 3) using 1
    norm_num
  have hs := IsMESRun.step hi (two_step 0 (.inl rfl) ∅ (by simp) _ (by norm_num) (by norm_num))
  have heq : insert 0 (∅ : Finset (Fin 4)) = {0} := by simp
  rw [heq] at hs
  convert hs using 1
  funext i
  fin_cases i <;> norm_num [middle, ballots, min_def]

private theorem at_last : IsMESRun ballots 3 {0, 1} last := by
  have hs := IsMESRun.step at_middle (two_step 1 (.inr rfl) {0} (by decide) middle
    (by norm_num [middle]) (by norm_num [middle]))
  have heq : (insert 1 ({0} : Finset (Fin 4))) = {0, 1} := by decide
  rw [heq] at hs
  convert hs using 1
  funext i
  fin_cases i <;> norm_num [middle, last, ballots, min_def]

private theorem terminal : IsMESOutput ballots 3 {0, 1} := by
  refine ⟨last, at_last, fun c hc ha => ?_⟩
  rcases two_supported c ha with rfl | rfl <;> simp at hc

-- Two of three voters can claim exactly two out of three seats, at equality.
-- A short outcome already supplies both representatives; requiring the
-- committee to be filled first or returning only JR would miss this test.
example : ({0, 1} : Finset (Fin 4)).card < 3 ∧ ProvidesEJR ballots 3 {0, 1} ∧
    ¬ ProvidesEJR ballots 3 {0} := by
  refine ⟨by simp, terminal.providesEJR, ?_⟩
  intro h
  let S : Finset (Fin 3) := {0, 1}
  have hA : ∀ i ∈ S, ({0, 1} : Finset (Fin 4)) ⊆ ballots i := by
    intro i hi
    fin_cases i <;> simp_all [S, ballots]
  obtain ⟨i, _, hi⟩ := h {0, 1} S (by simp [S]) hA (by norm_num [S])
  have hsub : ballots i ∩ {0} ⊆ {0} := Finset.inter_subset_right
  have hle := Finset.card_le_card hsub
  norm_num at hi hle
  omega

-- The abstainer keeps one, so two winners plus one remaining equals k=3.
example : (({0, 1} : Finset (Fin 4)).card : ℝ) + ∑ i, last i = 3 :=
  at_last.budget_conservation

-- Adding an unsupported candidate preserves EJR but cannot preserve
-- priceability. The empty ballot's unused money is not transferable.
example : Priceable ballots {0, 1} ∧ IsMESCompletion 3 ({0, 1} : Finset (Fin 4)) {0, 1, 2} ∧
    ProvidesEJR ballots 3 {0, 1, 2} ∧ ¬ Priceable ballots {0, 1, 2} := by
  have hU : IsMESCompletion 3 ({0, 1} : Finset (Fin 4)) {0, 1, 2} := by
    constructor <;> decide
  obtain ⟨hp, _, hE⟩ := terminal.guarantees (by decide) (by decide)
  refine ⟨hp, hU, hE _ hU, fun h => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_approver (c := 2) (by decide)
  fin_cases i <;> norm_num [ballots] at hi

private def disjointBallots (i : Fin 2) : Finset (Fin 2) := {i}
private def disjointPayment (i c : Fin 2) : ℝ := if i = 0 ∧ c = 0 then 1 else 0

-- The losing voter's entire budget equals the price. This is priceable
-- under the source's weak residual condition, not the stronger MES one.
example : Priceable disjointBallots {0} := by
  refine ⟨1, disjointPayment, one_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c
    fin_cases i <;> fin_cases c <;> norm_num [disjointPayment]
  · intro i
    fin_cases i <;> norm_num [disjointPayment, Fin.sum_univ_two]
  · intro i c h
    fin_cases i <;> fin_cases c <;> norm_num [disjointBallots] at h
    all_goals norm_num [disjointPayment]
  · intro c h
    have hc : c = 0 := Finset.mem_singleton.mp h
    subst c
    norm_num [disjointPayment, Fin.sum_univ_two]
  · intro c h
    fin_cases c <;> norm_num at h
    norm_num [disjointBallots, disjointPayment, Fin.sum_univ_two]
  · intro c h
    rw [Finset.sum_filter]
    fin_cases c <;> norm_num at h
    norm_num [disjointBallots, disjointPayment, Fin.sum_univ_two]

private noncomputable def unequalCosts (p : Fin 3) : ℝ := if p = 0 then 3 / 5 else 1 / 2
private noncomputable def additive (_ : Unit) (p : Fin 3) : ℝ := if p = 0 then 9 / 10 else 7 / 10

private noncomputable def weighted :
    MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting.PBInstance Unit (Fin 3) where
  cost := unequalCosts
  budget := 1
  ballot := fun _ => Finset.univ
  cost_pos p := by fin_cases p <;> norm_num [unequalCosts]
  budget_pos := one_pos

-- With one voter, the cap is cost/utility when the project is affordable.
-- Project 0 wins and leaves too little for either remaining project.
example : unequalCosts 0 / additive () 0 < unequalCosts 1 / additive () 1 ∧
    unequalCosts 0 / additive () 0 < unequalCosts 2 / additive () 2 ∧
    1 - unequalCosts 0 < unequalCosts 1 ∧ 1 - unequalCosts 0 < unequalCosts 2 := by
  norm_num [unequalCosts, additive]

-- The claim {1,2} witnesses failure of full additive EJR, even though
-- inserting its project 1 gives strictly more utility than the claim.
example : ¬ weighted.SatisfiesAdditiveEJR additive {0} ∧
    (∑ p ∈ ({1, 2} : Finset (Fin 3)), additive () p) <
      ∑ p ∈ ({0, 1} : Finset (Fin 3)), additive () p := by
  refine ⟨?_, by norm_num [additive, Finset.sum_insert]⟩
  intro h
  have hcoh : weighted.IsAlphaCohesiveGroup additive (additive ()) {()} {1, 2} := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro p
      fin_cases p <;> norm_num [additive]
    · norm_num [weighted, unequalCosts, Finset.sum_insert]
    · intro i _ p _
      cases i
      exact le_rfl
  obtain ⟨i, _, he⟩ := h (additive ()) {1, 2} {()} hcoh
  cases i
  norm_num [additive, Finset.sum_insert] at he

end MathlibExtTest.GameTheory.EqualSharesEJR
