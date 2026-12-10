/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ProfileHMMHittingProbabilities
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Checks for profile HMM hitting probabilities

Two length-two profiles have the same insert self-loop but different exit destinations.
The one-column example has no internal insert; the absorbing example has missing terminal mass.
Source: Schuster-Böckler, Schultz and Rahmann (2004), Propositions 1–3.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.ProfileHMMHittingProbabilities

open Cslib.Bioinformatics.HMM ProfileHMM
open Domains.Biology.ComputationalBiology.ProfileHMMHittingProbabilities

private noncomputable def trans (plan7 : Bool) : ℕ → ProfileState → ProfileState → ℝ
  | 0, .M, .M => 2 / 3
  | 0, .M, .D => 1 / 3
  | 1, .M, .M | 1, .M, .D => 1 / 4
  | 1, .M, .I | 1, .I, .I => 1 / 2
  | 1, .D, .M => if plan7 then 3 / 4 else 1 / 2
  | 1, .D, .D => 1 / 4
  | 1, .D, .I | 1, .I, .D => if plan7 then 0 else 1 / 4
  | 1, .I, .M => if plan7 then 1 / 2 else 1 / 4
  | _, _, _ => 0

private noncomputable def model (plan7 : Bool) : ProfileHMM 2 Unit ℝ where
  trans := trans plan7
  stop _ := 1
  emitM _ _ := 1
  emitI _ _ := 1

private theorem stochastic (b : Bool) : (model b).IsStochastic where
  no_I₀ s := by cases s <;> rfl
  no_I_last s := by cases s <;> rfl
  nonneg k hk s t _ := by
    interval_cases k <;> cases s <;> cases t <;> cases b <;> norm_num [model, trans]
  sum_eq_one k hk s h := by
    interval_cases k
    · obtain rfl := h rfl
      norm_num [model, trans]
    · cases s <;> cases b <;> norm_num [model, trans]
  stop_eq_one _ _ _ := rfl
  self_lt_one k h hk := by interval_cases k; norm_num [model, trans]

private theorem isPlan7 : (model true).IsPlan7 where
  no_DI k := by rcases k with _ | _ | k <;> rfl
  no_ID k := by rcases k with _ | _ | k <;> rfl
  no_I₀ s := by cases s <;> rfl
  no_I_last s := by cases s <;> rfl

example : ¬ (model false).IsPlan7 := by
  intro hp
  have hz := hp.no_DI 1
  norm_num [model, trans] at hz

example : matchExitWithin (model false) 1 0 = 0 ∧ matchExitWithin (model false) 1 3 = 7 / 16 ∧
    matchExit (model false) 1 = 1 / 2 := by
  norm_num [matchExitWithin, matchExit, model, trans]

example : (∑' k : ℕ, (1 / 2 : ℝ) ^ k * (1 / 4)) = 1 / 2 := by
  calc _ = matchExit (model false) 1 :=
          (hasSum_insert_exit_match (stochastic false) (i := 1) (by decide) (by decide)).tsum_eq
       _ = _ := by norm_num [matchExit, model, trans]

example : (∑' k : ℕ, (model false).walkFrom (.I, 1) (List.replicate k .I ++ [.M])) = 1 / 2 := by
  have h := (hasSum_walkFrom_insert_exit_match (stochastic false) (i := 1)
    (by decide) (by decide) []).tsum_eq
  norm_num [matchExit, model, trans, walkFrom] at h ⊢
  exact h

private theorem sam_values : (model false).hit .M 1 = 2 / 3 ∧ (model false).hit .I 1 = 5 / 12 ∧
    (model false).hit .M 2 = 13 / 24 ∧ (model false).contrib .I 1 = 5 / 6 := by
  obtain ⟨-, -, hd, hstart, hstep, -, -, -, hc, -⟩ :=
    hit_contrib (model false) (stochastic false) (fun _ => 1)
  have hm : (model false).hit .M 1 = 2 / 3 := hstart (by decide)
  have hd1 : (model false).hit .D 1 = 1 / 3 := by rw [hd 1 (by decide) (by decide), hm]; norm_num
  obtain ⟨hentry, hm'⟩ := hstep 1 (by decide) (by decide)
  have hi : (model false).hit .I 1 = 5 / 12 := by
    rw [hentry, hm, hd1]; norm_num [model, trans]
  refine ⟨hm, hi, ?_, ?_⟩
  · rw [hm', hm, hd1, hi]; norm_num [model, trans]
  · rw [(hc 1 (by decide) (by decide)).2.1, hi]; norm_num [model, trans]

example : (model false).hit .M 2 - ((model false).hit .M 1 * (1 / 4) +
    (model false).hit .D 1 * (1 / 2) + (model false).hit .I 1 * matchExitWithin (model false) 1 3) =
      5 / 192 := by
  have h := forward_match_truncation (stochastic false) (i := 1) (by decide) (by decide) 3
  rw [sam_values.2.1] at h ⊢
  convert h using 1 <;> norm_num [matchExit, model, trans]

example : (model false).expectedLength = 49 / 24 ∧
    ((model false).logoStack (fun _ => 1) .I 1).width -
      ((model false).logoStack (fun _ => 1) .I 1).hitWidth = 5 / 12 := by
  obtain ⟨hm, hi, hm', hc⟩ := sam_values
  obtain ⟨-, -, -, -, -, -, -, -, -, hlen, -⟩ :=
    hit_contrib (model false) (stochastic false) (fun _ => 1)
  constructor
  · rw [hlen]
    simp only [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 (2 - 1) = {1} by decide,
      Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton, hm, hi,
      hm']
    norm_num [model, trans]
  · rw [insertStack_repeatWidth (stochastic false) _ (by decide) (by decide), hc]
    norm_num [model, trans]

example : HasSum (fun k : ℕ => (k : ℝ) * ∑' w,
    if letters .I 1 w = k then (model false).walkProb w else 0) (5 / 6) := by
  rw [← sam_values.2.2.2]
  exact (insert_contribution_series (stochastic false) (by decide) (by decide)).2

example : matchExit (model true) 1 = 1 ∧ (model true).hit .I 1 = 1 / 3 ∧
    (model true).hit .M 2 = 3 / 4 := by
  obtain ⟨-, -, hd, hstart, -, hplan, -⟩ := hit_contrib (model true) (stochastic true) (fun _ => 1)
  have hm : (model true).hit .M 1 = 2 / 3 := hstart (by decide)
  have hd1 : (model true).hit .D 1 = 1 / 3 := by rw [hd 1 (by decide) (by decide), hm]; norm_num
  obtain ⟨hentry, hm'⟩ := hplan isPlan7 1 (by decide) (by decide)
  have hi : (model true).hit .I 1 = 1 / 3 := by rw [hentry, hm]; norm_num [model, trans]
  refine ⟨(plan7_insert_exit (stochastic true) isPlan7 (by decide) (by decide)).2, hi, ?_⟩
  rw [hm', hm, hd1, hi]; norm_num [model, trans]

private noncomputable def single : ProfileHMM 1 Unit ℝ where
  trans k s t := if k = 0 ∧ s = .M then (if t = .M then 1 / 3 else if t = .D then 2 / 3 else 0)
    else 0
  stop _ := 1
  emitM _ _ := 1
  emitI _ _ := 1

example : single.expectedLength = 1 / 3 := by
  have hs : single.IsStochastic := {
    no_I₀ := by intro s; cases s <;> rfl
    no_I_last := by intro s; rfl
    nonneg := by intro k hk s t h; interval_cases k; cases t <;> norm_num [single, h rfl]
    sum_eq_one := by intro k hk s h; interval_cases k; norm_num [single, h rfl]
    stop_eq_one := by intros; rfl
    self_lt_one := by intros; omega }
  obtain ⟨-, -, -, hstart, -, -, -, -, -, hlen, -⟩ := hit_contrib single hs (fun _ => 1)
  have hm : single.hit .M 1 = 1 / 3 := hstart (by decide)
  rw [hlen]
  norm_num [Finset.Icc_self, hm]

private noncomputable def trappedTrans : ℕ → ProfileState → ProfileState → ℝ
  | 0, .M, .M | 1, .I, .I | 1, .D, .D => 1
  | 1, .M, .M | 1, .M, .I => 1 / 2
  | _, _, _ => 0

private noncomputable def trapped : ProfileHMM 2 Unit ℝ := { model true with trans := trappedTrans }

example : trapped.IsPlan7 ∧ ∀ k < 2, ∀ s : ProfileState, (k = 0 → s = .M) →
    trapped.trans k s .M + trapped.trans k s .D + trapped.trans k s .I = 1 := by
  refine ⟨{
    no_DI := by intro k; rcases k with _ | _ | k <;> rfl
    no_ID := by intro k; rcases k with _ | _ | k <;> rfl
    no_I₀ := by intro s; cases s <;> rfl
    no_I_last := by intro s; cases s <;> rfl }, ?_⟩
  intro k hk s h
  interval_cases k
  · obtain rfl := h rfl
    norm_num [trapped, trappedTrans]
  · cases s <;> norm_num [trapped, trappedTrans]

private theorem trapped_walk (w : List ProfileState) :
    trapped.walkProb w = if w = [.M, .M] then 1 / 2 else 0 := by
  have hloop (v : List ProfileState) : trapped.walkFrom (.I, 1) v = 0 := by
    induction v with
    | nil => norm_num [walkFrom]
    | cons t v ih =>
      cases t with
      | M | D => simp [walkFrom, trapped, trappedTrans]
      | I => simpa [walkFrom, trapped, trappedTrans, next] using ih
  have hend (v : List ProfileState) : trapped.walkFrom (.M, 2) v = if v = [] then 1 else 0 := by
    cases v with
    | nil => rfl
    | cons t v => cases t <;> simp [walkFrom, trapped, trappedTrans]
  cases w with
  | nil => norm_num [walkProb, walkFrom]
  | cons s v =>
    cases s with
    | I | D => simp [walkProb, walkFrom, trapped, trappedTrans]
    | M =>
      cases v with
      | nil => norm_num [walkProb, walkFrom, next, trapped, trappedTrans]
      | cons t v =>
        have ht (k s u) : trapped.trans k s u = trappedTrans k s u := rfl
        cases t <;> simp [walkProb, walkFrom, next, hloop, hend, ht, trappedTrans]

private theorem trapped_hit (s : ProfileState) (i : ℕ) :
    trapped.hit s i = if (s, i) ∈ visitsFrom (.M, 0) [.M, .M] then 1 / 2 else 0 := by
  rw [hit, tsum_eq_single [.M, .M]]
  · simp [trapped_walk]
  · intro w hw
    simp [trapped_walk, hw]

example : ¬ trapped.IsStochastic ∧ trapped.hit .M 1 = 1 / 2 ∧
    trapped.hit .M 1 ≠ trapped.trans 0 .M .M ∧ trapped.hit .D 2 ≠ 1 - trapped.hit .M 2 := by
  refine ⟨fun hs => ?_, ?_⟩
  · have h := hs.self_lt_one 1 (by decide) (by decide)
    norm_num [trapped, trappedTrans] at h
  · simp only [trapped_hit]
    norm_num [visitsFrom, next, trapped, trappedTrans]

end DomainsTest.Biology.ComputationalBiology.ProfileHMMHittingProbabilities
