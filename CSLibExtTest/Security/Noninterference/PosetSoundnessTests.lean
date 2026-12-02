/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.Noninterference.PosetSoundness

/-!
Tests for fixed-domain IMP security typing over a partial order with incomparable classes.
The runs below use the public evaluation equations and big-step rules, not type soundness.
-/

namespace Cslib.Security.InformationFlow.Tests

open IMP

private inductive Class where
  | low | left | right

local instance : PartialOrder Class where
  le a b := a = .low ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with h | rfl
    · exact Or.inl h
    · exact hbc
  le_antisymm _ _ hab hba := by
    rcases hab with h | h
    · rcases hba with h' | h'
      · exact h.trans h'.symm
      · exact h'.symm
    · exact h

private theorem class_le_iff {a b : Class} : a ≤ b ↔ a = .low ∨ a = b := Iff.rfl

-- The two upper classes have no common upper bound.
example : ¬ ∃ k : Class, Class.left ≤ k ∧ Class.right ≤ k := by
  rintro ⟨k, hl, hr⟩
  cases k <;> simp [class_le_iff] at hl hr

private def D : Set ℕ := {x | x = 0 ∨ x = 1 ∨ x = 2}
private theorem h0 : 0 ∈ D := Or.inl rfl
private theorem h1 : 1 ∈ D := Or.inr (Or.inl rfl)

private def Γ (x : D) : Class := if x.val = 0 then .left else if x.val = 1 then .right else .low

private def state (l r padding : ℕ) : ℕ → ℕ :=
  fun x => if x = 0 then l else if x = 1 then r else if x = 2 then 7 else padding

private abbrev Agree (s t : ℕ → ℕ) : Prop := LowEquiv Γ .left (s ∘ Subtype.val) (t ∘ Subtype.val)

private theorem agree_left {s t : State} (hl : s 0 = t 0) (hlo : s 2 = t 2) : Agree s t := by
  apply lowEquiv_iff.mpr
  intro x hx
  have hD : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := x.property
  rcases hD with h | h | h
  · simpa only [Function.comp_apply, h] using hl
  · simp [Γ, h, class_le_iff] at hx
  · simpa only [Function.comp_apply, h] using hlo

private theorem const_reads {k : Class} {n : ℕ} : PosetReads Γ k {x | (AExp.const n).Occurs x} :=
  PosetReads.mk fun _ hx => nomatch hx

private def secretZero : BExp := .eq (.var 1) (.const 0)
private def branch : Cmd := .ite secretZero (.assign 1 (.const 3)) (.assign 1 (.const 9))

private theorem secret_reads : PosetReads Γ .right {x | secretZero.Occurs x} := by
  refine PosetReads.mk fun x hx => ?_
  change (BExp.eq (.var 1) (.const 0)).Occurs x at hx
  cases hx with
  | eqLeft h => cases h; exact ⟨h1, le_rfl⟩
  | eqRight h => cases h

private theorem branch_secure : PosetCmdSecure Γ .low branch :=
  .sub (class_le_iff.mpr (Or.inl rfl))
    (.ite le_rfl secret_reads (.assign h1 const_reads) (.assign h1 const_reads))

private def s : ℕ → ℕ := state 4 0 100
private def t : ℕ → ℕ := state 4 1 200
private def sBranch : ℕ → ℕ := Function.update s 1 3
private def tBranch : ℕ → ℕ := Function.update t 1 9

private theorem branch_s : BigStep branch s sBranch :=
  .iteTrue (by simp [secretZero, s, state]) (BigStep.assign_iff.mpr (by simp [sBranch]))

private theorem branch_t : BigStep branch t tBranch :=
  .iteFalse (by simp [← Bool.not_eq_true, secretZero, t, state])
    (BigStep.assign_iff.mpr (by simp [tBranch]))

-- Location 1 takes different values; both visible locations and the out-of-domain padding
-- behave as calculated. The observer sees class `left` and the strictly lower class `low`.
example : BigStep branch s sBranch ∧ BigStep branch t tBranch ∧ Agree sBranch tBranch ∧
    sBranch 1 = 3 ∧ tBranch 1 = 9 ∧ sBranch 3 = 100 ∧ tBranch 3 = 200 := by
  refine ⟨branch_s, branch_t, agree_left ?_ ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sBranch, tBranch, s, t, state, Function.update_of_ne]

example : ¬ LowEquiv Γ .right (sBranch ∘ Subtype.val) (tBranch ∘ Subtype.val) := by
  intro h
  have hsecret := lowEquiv_iff.mp h ⟨1, h1⟩ le_rfl
  simp [sBranch, tBranch] at hsecret

-- Client: changes outside the typing domain do not enter initial or final low equivalence.
example : Agree sBranch tBranch :=
  poset_termination_insensitive_noninterference branch_secure branch_s branch_t
    (agree_left (by simp [s, t, state]) (by simp [s, t, state]))

private def hiddenLoop : Cmd := .while (.not secretZero) (.assign 1 (.const 0))
private def tLoop : ℕ → ℕ := Function.update t 1 0

private theorem hidden_loop_secure : PosetCmdSecure Γ .right hiddenLoop := by
  apply PosetCmdSecure.loop le_rfl _ (.assign h1 const_reads)
  refine PosetReads.mk fun x hx => ?_
  change (BExp.not secretZero).Occurs x at hx
  cases hx with
  | not h => exact secret_reads.bound x h

-- One run takes no iterations, the other takes exactly one; both outputs still show 4 and 7.
private theorem hidden_loop_runs :
    BigStep hiddenLoop s s ∧ BigStep hiddenLoop t tLoop ∧ Agree s tLoop ∧ tLoop 1 = 0 := by
  refine ⟨.whileFalse ?_, .whileTrue ?_ (BigStep.assign_iff.mpr ?_) (.whileFalse ?_),
    agree_left ?_ ?_, ?_⟩
  · simp [← Bool.not_eq_true, secretZero, s, state]
  · simp [← Bool.not_eq_true, secretZero, t, state]
  · simp [tLoop]
  · simp [← Bool.not_eq_true, secretZero, tLoop]
  · simp [s, tLoop, t, state, Function.update_of_ne]
  · simp [s, tLoop, t, state, Function.update_of_ne]
  · simp [tLoop]

example : Agree s tLoop :=
  poset_termination_insensitive_noninterference hidden_loop_secure hidden_loop_runs.1
    hidden_loop_runs.2.1 (agree_left (by simp [s, t, state]) (by simp [s, t, state]))

private def visibleGuard : BExp := .eq (.var 0) (.const 4)
private def bump : AExp := .add (.var 0) (.const 1)
private def visibleSeq : Cmd :=
  .seq (.while visibleGuard (.assign 0 (.const 8))) (.assign 0 bump)

private theorem visible_secure : PosetCmdSecure Γ .left visibleSeq := by
  refine .seq (.loop le_rfl (PosetReads.mk ?_) (.assign h0 const_reads))
    (.assign h0 (PosetReads.mk ?_))
  · intro x hx
    change (BExp.eq (.var 0) (.const 4)).Occurs x at hx
    cases hx with
    | eqLeft h => cases h; exact ⟨h0, le_rfl⟩
    | eqRight h => cases h
  · intro x hx
    change (AExp.add (.var 0) (.const 1)).Occurs x at hx
    cases hx with
    | addLeft h => cases h; exact ⟨h0, le_rfl⟩
    | addRight h => cases h

private theorem visible_run (r padding : ℕ) :
    BigStep visibleSeq (state 4 r padding) (Function.update (state 4 r padding) 0 9) := by
  let middle := Function.update (state 4 r padding) 0 8
  apply BigStep.seq (middle := middle)
  · refine .whileTrue ?_ (BigStep.assign_iff.mpr ?_) (.whileFalse ?_)
    · simp [visibleGuard, state]
    · simp [middle]
    · simp [← Bool.not_eq_true, visibleGuard, middle]
  · apply BigStep.assign_iff.mpr
    simp [bump, middle, Function.update_idem]

-- The low loop writes 8; the next command reads that new value and writes 9, not 5.
example :
    let s' := Function.update s 0 9
    let t' := Function.update t 0 9
    BigStep visibleSeq s s' ∧ BigStep visibleSeq t t' ∧ Agree s' t' ∧ s' 0 = 9 ∧ t' 0 = 9 := by
  refine ⟨visible_run _ _, visible_run _ _, agree_left ?_ ?_, ?_, ?_⟩ <;>
    simp [s, t, state, Function.update_of_ne]

example : Agree (Function.update s 0 9) (Function.update t 0 9) :=
  poset_termination_insensitive_noninterference visible_secure (visible_run 0 100)
    (visible_run 1 200) (agree_left (s := s) (t := t) (by simp [s, t, state]) (by simp [s, t, state]))

-- A write cannot introduce a location outside the chosen domain, even with a literal RHS.
example (k : Class) : ¬ PosetCmdSecure Γ k (.assign 3 (.const 0)) := by
  intro h
  generalize heq : Cmd.assign 3 (.const 0) = c at h
  induction h with
  | assign hx _ => cases heq; simp [D] at hx
  | sub _ _ ih => exact ih heq
  | skip | seq | ite | loop => cases heq

-- Nor may a value from the incomparable class `right` be assigned to a `left` location.
example (k : Class) : ¬ PosetCmdSecure Γ k (.assign 0 (.var 1)) := by
  intro h
  generalize heq : Cmd.assign 0 (.var 1) = c at h
  induction h with
  | assign _ hr =>
      cases heq
      obtain ⟨_, hbound⟩ := hr.bound 1 AExp.Occurs.var
      simp [Γ, class_le_iff] at hbound
  | sub _ _ ih => exact ih heq
  | skip | seq | ite | loop => cases heq

private theorem assign_class_le {x : ℕ} {a : AExp} {k : Class} (hx : x ∈ D)
    (hc : PosetCmdSecure Γ k (.assign x a)) : k ≤ Γ ⟨x, hx⟩ := by
  generalize heq : Cmd.assign x a = c at hc
  induction hc with
  | assign _ _ => cases heq; exact le_rfl
  | sub hjk _ ih => exact hjk.trans (ih heq)
  | skip | seq | ite | loop => cases heq

-- A guard at `right` cannot control a write at the incomparable class `left`.
example (k : Class) : ¬ PosetCmdSecure Γ k (.ite secretZero (.assign 0 (.const 3)) .skip) := by
  intro hc
  generalize heq : Cmd.ite secretZero (.assign 0 (.const 3)) .skip = c at hc
  induction hc with
  | ite hg hr hthen _ =>
      cases heq
      obtain ⟨_, hbound⟩ := hr.bound 1 (BExp.Occurs.eqLeft AExp.Occurs.var)
      have hflow := hbound.trans (hg.trans (assign_class_le h0 hthen))
      simp [Γ, class_le_iff] at hflow
  | sub _ _ ih => exact ih heq
  | skip | assign | seq | loop => cases heq

-- The common domain can be empty; even unequal ambient stores then agree on every observation.
example : LowEquiv (fun (_ : (∅ : Set ℕ)) => Class.low) Class.left
    (s ∘ Subtype.val) (t ∘ Subtype.val) :=
  lowEquiv_iff.mpr fun x _ => (Set.notMem_empty x.val x.property).elim

end Cslib.Security.InformationFlow.Tests
