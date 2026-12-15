/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.TimelineBased.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for timeline-based planning

Concrete probes of `Cslib.Planning.TimelineBased`: intervals and `Intv_(0,∞)`, the timeline of
Figure 1 of Bozzelli, Molinari, Montanari and Peron, the three kinds of atoms, the future semantics
of trigger rules, its boundary case of equal start times, two state variables, well-formedness,
future plans, and the coding of domains.
-/

@[expose] public section

set_option autoImplicit false

open Cslib.Planning.TimelineBased

namespace CSLibExtTest.Planning.TimelineBased

/-! ### Intervals -/

/-- The interval `[1, 3[`. -/
def oneThree : Intv := ⟨1, true, some 3, false⟩

example : (1 : ℝ) ∈ oneThree.toSet := by norm_num [oneThree, Intv.toSet]

example : (5 / 2 : ℝ) ∈ oneThree.toSet := by norm_num [oneThree, Intv.toSet]

example : (3 : ℝ) ∉ oneThree.toSet := by norm_num [oneThree, Intv.toSet]

example : (1 / 2 : ℝ) ∉ oneThree.toSet := by norm_num [oneThree, Intv.toSet]

/-- The interval `]0, ∞[`; the flag of an infinite right endpoint does not matter. -/
def positive : Intv := ⟨0, false, none, true⟩

example : (0 : ℝ) ∉ positive.toSet := by simp [positive, Intv.toSet]

example : (1000 : ℝ) ∈ positive.toSet := by norm_num [positive, Intv.toSet]

/-- The interval `[1, 1]`. -/
def exactlyOne : Intv := ⟨1, true, some 1, true⟩

example : (1 : ℝ) ∈ exactlyOne.toSet := by norm_num [exactlyOne, Intv.toSet]

example : (2 : ℝ) ∉ exactlyOne.toSet := by norm_num [exactlyOne, Intv.toSet]

/-- The interval `[0, 0]`. -/
def exactlyZero : Intv := ⟨0, true, some 0, true⟩

example (t : ℝ) : t ∈ exactlyZero.toSet ↔ t = 0 := by
  simp only [exactlyZero, Intv.toSet, ite_true, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic,
    Nat.cast_zero]
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith
  · rintro rfl
    simp

/-- Every interval is a set of nonnegative reals. -/
example (I : Intv) (t : ℝ) (h : t ∈ I.toSet) : 0 ≤ t := by
  have h₀ : (0 : ℝ) ≤ I.left := Nat.cast_nonneg _
  have h₁ := h.1
  cases hc : I.leftClosed <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false,
    Set.mem_Ici, Set.mem_Ioi] at h₁ <;> linarith

/-- An interval whose right endpoint is below its left one is empty. -/
example : (⟨3, true, some 1, true⟩ : Intv).toSet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
  simp only [Intv.toSet, ite_true, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic] at ht
  norm_num at ht
  linarith [ht.1, ht.2]

/-- An interval whose endpoints are equal and which excludes one of them, here `[2, 2[`, is
empty. -/
example : (⟨2, true, some 2, false⟩ : Intv).toSet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
  simp only [Intv.toSet, ite_true, Bool.false_eq_true, ite_false, Set.mem_inter_iff, Set.mem_Ici,
    Set.mem_Iio] at ht
  norm_num at ht
  linarith [ht.1, ht.2]

example : positive.InZeroInf := Or.inl rfl

example : exactlyZero.InZeroInf := Or.inr ⟨rfl, rfl⟩

/-- `[1, 3[` is bounded and its left endpoint is not `0`. -/
example : ¬ oneThree.InZeroInf := by simp [oneThree, Intv.InZeroInf]

/-- `]0, 1]` is bounded and not left-closed. -/
example : ¬ (⟨0, false, some 1, true⟩ : Intv).InZeroInf := by simp [Intv.InZeroInf]

/-! ### The timeline of Figure 1 of the source -/

/-- The state variable of Figure 1 of the source, with the values `a`, `b`, `c` written `0`, `1`,
`2`: `D(a) = [5, 8]`, `D(b) = [1, 4]`, `D(c) = [2, ∞[`, and `b ∈ T(a)`, `c ∈ T(b)`, `b ∈ T(c)`. -/
def figureVar : StateVar where
  dur := [⟨5, true, some 8, true⟩, ⟨1, true, some 4, true⟩, ⟨2, true, none, false⟩]
  next := [(0, 1), (1, 2), (2, 1)]

/-- The timeline `(a, 7)(b, 3)(c, 3.9)`, the first three tokens of the timeline of Figure 1. -/
def figureTimeline : Timeline := [(0, 7), (1, 3), (2, 3.9)]

example : figureVar.IsTimeline figureTimeline := by
  refine ⟨by simp [figureTimeline], ?_, by simp [figureTimeline, figureVar]⟩
  intro t ht
  simp only [figureTimeline, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨_, rfl, by norm_num [Intv.toSet]⟩
  · exact ⟨_, rfl, by norm_num [Intv.toSet]⟩
  · exact ⟨_, rfl, by norm_num [Intv.toSet]⟩

/-- Its tokens start at `0`, `7` and `10`, and the last one ends at `13.9`. -/
example : figureTimeline.time .start 0 = 0 ∧ figureTimeline.time .start 1 = 7 ∧
    figureTimeline.time .start 2 = 10 ∧ figureTimeline.time .finish 2 = 13.9 := by
  norm_num [figureTimeline, Timeline.time]

/-- Each token ends where the next one starts. -/
example (π : Timeline) (i : ℕ) : π.time .finish i = π.time .start (i + 1) := rfl

/-- A timeline is nonempty. -/
example : ¬ figureVar.IsTimeline [] := fun h ↦ h.1 rfl

/-- The duration `9` of `a` is outside `D(a) = [5, 8]`. -/
example : ¬ figureVar.IsTimeline [(0, 9)] := by
  rintro ⟨-, h, -⟩
  obtain ⟨I, hI, h₉⟩ := h (0, 9) (List.mem_singleton_self _)
  simp only [figureVar, List.getElem?_cons_zero, Option.some.injEq] at hI
  subst hI
  norm_num [Intv.toSet] at h₉

/-- `c` is not a successor of `a`. -/
example : ¬ figureVar.IsTimeline [(0, 7), (2, 3)] := by
  rintro ⟨-, -, h⟩
  simp [figureVar] at h

/-- `3` is not a value of the state variable. -/
example : ¬ figureVar.IsTimeline [(3, 1)] := by
  rintro ⟨-, h, -⟩
  obtain ⟨I, hI, -⟩ := h (3, 1) (List.mem_singleton_self _)
  simp [figureVar] at hI

/-! ### Rules, the future semantics and future plans -/

/-- A state variable with the values `0` and `1`, each the successor of the other, and the
durations `]0, ∞[`. -/
def alternating : StateVar where
  dur := [positive, positive]
  next := [(0, 1), (1, 0)]

/-- The trigger-less rule `⊤ → ∃ o₀[x = 1]. ⊤`: some token has the value `1`. -/
def goal : Rule where
  trigger := none
  disjuncts := [⟨[⟨0, 0, 1⟩], []⟩]

/-- The trigger rule `o₀[x = 1] → ∃ o₁[x = 0]. ⊤`: under the future semantics, every token with
the value `1` is followed by a token with the value `0`. -/
def answer : Rule where
  trigger := some ⟨0, 0, 1⟩
  disjuncts := [⟨[⟨1, 0, 0⟩], []⟩]

/-- The domain with the state variable `alternating` and the rules `goal` and `answer`. -/
def alternatingDomain : Domain where
  vars := [alternating]
  rules := [goal, answer]

/-- The timeline `(0, 1)(1, 1)`. -/
def early : Timeline := [(0, 1), (1, 1)]

/-- The timeline `(0, 1)(1, 1)(0, 1)`. -/
def late : Timeline := [(0, 1), (1, 1), (0, 1)]

/-- `(0, 1)(1, 1)(0, 1)` is a timeline of `alternating`. -/
theorem alternating_isTimeline_late : alternating.IsTimeline late := by
  refine ⟨by simp [late], ?_, by simp [late, alternating]⟩
  intro t ht
  simp only [late, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact ⟨positive, rfl, by norm_num [positive, Intv.toSet]⟩

/-- In `(0, 1)(1, 1)` the only token with the value `0` starts before the token with the value
`1`, so `answer` fails under the future semantics. -/
example : ¬ answer.HoldsFuture alternatingDomain fun _ ↦ early := by
  intro h
  obtain ⟨E, hE, asg, -, h₀, ⟨hq, -⟩, hf⟩ := h 1 rfl
  simp only [answer, List.mem_singleton] at hE
  subst hE
  obtain ⟨-, hv⟩ := hq ⟨1, 0, 0⟩ (List.mem_singleton_self _)
  have h₁ := hf ⟨1, 0, 0⟩ (List.mem_singleton_self _)
  rcases hk : (asg 1).2 with _ | _ | k
  · simp only [eventTime, h₀, hk, Timeline.time, early] at h₁
    norm_num at h₁
  · simp [hk, early] at hv
  · simp [hk, early] at hv

/-- In `(0, 1)(1, 1)(0, 1)` the token with the value `1` is followed by a token with the value
`0`, so `answer` holds under the future semantics. -/
theorem answer_holdsFuture_late : answer.HoldsFuture alternatingDomain fun _ ↦ late := by
  intro i hi
  have hi₁ : i = 1 := by
    rcases i with _ | _ | _ | i <;> simp [late] at hi ⊢
  subst hi₁
  refine ⟨_, List.mem_singleton_self _, fun o ↦ if o = 0 then (0, 1) else (0, 2), ?_, rfl, ?_, ?_⟩
  · intro o
    dsimp only
    split_ifs <;> simp [alternatingDomain, late]
  · refine ⟨fun q hq ↦ ?_, by simp⟩
    rw [List.mem_singleton] at hq
    subst hq
    simp [late]
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [eventTime, Timeline.time, late]

/-- `(0, 1)(1, 1)(0, 1)` is a future plan of `alternatingDomain`. -/
example : alternatingDomain.HasFuturePlan := by
  refine ⟨fun _ ↦ late, fun x X hX ↦ ?_, fun R hR ↦ ?_⟩
  · rcases x with _ | x
    · simp only [alternatingDomain, List.getElem?_cons_zero, Option.some.injEq] at hX
      exact hX ▸ alternating_isTimeline_late
    · simp [alternatingDomain] at hX
  · simp only [alternatingDomain, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · refine ⟨_, List.mem_singleton_self _, fun _ ↦ (0, 1),
        fun _ ↦ by simp [alternatingDomain, late], fun q hq ↦ ?_, by simp⟩
      rw [List.mem_singleton] at hq
      subst hq
      simp [late]
    · exact answer_holdsFuture_late

example : alternatingDomain.WellFormed := by
  intro R hR
  simp only [alternatingDomain, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl <;>
    simp [goal, answer, Domain.IsQuantifier, alternatingDomain, alternating]

example : alternatingDomain.IntervalsInZeroInf := by
  refine ⟨?_, ?_⟩
  · simp only [alternatingDomain, alternating, List.mem_singleton]
    rintro X rfl I hI
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hI
    exact hI ▸ Or.inl rfl
  · simp [alternatingDomain, goal, answer]

/-! ### Atoms -/

/-- The trigger rule `o₀[x = 1] → ∃ o₁[x = 0]. o₀ ≤^{s,s}_{[1,1]} o₁`: every token with the value
`1` is followed by a token with the value `0` that starts exactly one time unit later. -/
def answerAfterOne : Rule where
  trigger := some ⟨0, 0, 1⟩
  disjuncts := [⟨[⟨1, 0, 0⟩], [.interval 0 .start 1 .start exactlyOne]⟩]

example : answerAfterOne.HoldsFuture alternatingDomain fun _ ↦ late := by
  intro i hi
  have hi₁ : i = 1 := by
    rcases i with _ | _ | _ | i <;> simp [late] at hi ⊢
  subst hi₁
  refine ⟨_, List.mem_singleton_self _, fun o ↦ if o = 0 then (0, 1) else (0, 2), ?_, rfl, ?_, ?_⟩
  · intro o
    dsimp only
    split_ifs <;> simp [alternatingDomain, late]
  · refine ⟨fun q hq ↦ ?_, fun a ha ↦ ?_⟩
    · rw [List.mem_singleton] at hq
      subst hq
      simp [late]
    · rw [List.mem_singleton] at ha
      subst ha
      norm_num [Atom.Holds, eventTime, Timeline.time, late, exactlyOne, Intv.toSet]
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    norm_num [eventTime, Timeline.time, late]

/-- In `(0, 1)(1, 2)(0, 1)` the token with the value `0` after the token with the value `1`
starts two time units after it, so `answerAfterOne` fails. -/
example : ¬ answerAfterOne.HoldsFuture alternatingDomain fun _ ↦ [(0, 1), (1, 2), (0, 1)] := by
  intro h
  obtain ⟨E, hE, asg, -, h₀, ⟨hq, ha⟩, hf⟩ := h 1 rfl
  simp only [answerAfterOne, List.mem_singleton] at hE
  subst hE
  obtain ⟨-, hv⟩ := hq ⟨1, 0, 0⟩ (List.mem_singleton_self _)
  have h₁ := hf ⟨1, 0, 0⟩ (List.mem_singleton_self _)
  have h₂ := ha _ (List.mem_singleton_self _)
  rcases hk : (asg 1).2 with _ | _ | _ | k
  · simp only [eventTime, h₀, hk, Timeline.time] at h₁
    norm_num at h₁
  · simp [hk] at hv
  · simp only [Atom.Holds, eventTime, h₀, hk, Timeline.time] at h₂
    norm_num [exactlyOne, Intv.toSet] at h₂
  · simp [hk] at hv

/-- The trigger-less rule `⊤ → ∃ o₀[x = 1]. 1 ≤^{s}_{[0,0]} o₀ ∧ o₀ ≤^{e}_{[0,0]} 2`: some token
with the value `1` starts at time `1` and ends at time `2`. -/
def window : Rule where
  trigger := none
  disjuncts := [⟨[⟨0, 0, 1⟩], [.constLe 1 0 .start exactlyZero, .leConst 0 .finish 2 exactlyZero]⟩]

example : window.HoldsFuture alternatingDomain fun _ ↦ late := by
  refine ⟨_, List.mem_singleton_self _, fun _ ↦ (0, 1), fun _ ↦ by simp [alternatingDomain, late],
    fun q hq ↦ ?_, fun a ha ↦ ?_⟩
  · rw [List.mem_singleton] at hq
    subst hq
    simp [late]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      norm_num [Atom.Holds, eventTime, Timeline.time, late, exactlyZero, Intv.toSet]

/-- In `(0, 1)(1, 2)` the token with the value `1` ends at time `3`, so `window` fails. -/
example : ¬ window.HoldsFuture alternatingDomain fun _ ↦ [(0, 1), (1, 2)] := by
  rintro ⟨E, hE, asg, -, hq, ha⟩
  simp only [window, List.mem_singleton] at hE
  subst hE
  obtain ⟨-, hv⟩ := hq ⟨0, 0, 1⟩ (List.mem_singleton_self _)
  have h₂ := ha (.leConst 0 .finish 2 exactlyZero) (by simp)
  rcases hk : (asg 0).2 with _ | _ | k
  · simp [hk] at hv
  · simp only [Atom.Holds, eventTime, hk, Timeline.time] at h₂
    norm_num [exactlyZero, Intv.toSet] at h₂
  · simp [hk] at hv

/-! ### The equal-start boundary and two state variables -/

/-- The trigger rule `o₀[x = 1] → ∃ o₁[x = 1]. ⊤`, whose quantified token may be the trigger token
itself. -/
def selfAnswer : Rule where
  trigger := some ⟨0, 0, 1⟩
  disjuncts := [⟨[⟨1, 0, 1⟩], []⟩]

/-- In `(0, 1)(1, 1)` the token with the value `1` answers `selfAnswer` itself: under the future
semantics a quantified token may start exactly when the trigger token starts. -/
example : selfAnswer.HoldsFuture alternatingDomain fun _ ↦ early := by
  intro i hi
  have hi₁ : i = 1 := by
    rcases i with _ | _ | i <;> simp [early] at hi ⊢
  subst hi₁
  refine ⟨_, List.mem_singleton_self _, fun _ ↦ (0, 1), ?_, rfl, ⟨fun q hq ↦ ?_, by simp⟩,
    fun q _ ↦ le_rfl⟩
  · intro o
    simp [alternatingDomain, early]
  · rw [List.mem_singleton] at hq
    subst hq
    simp [early]

/-- The domain with two copies of `alternating` and the trigger-less rule
`⊤ → ∃ o₀[x₀ = 1] ∃ o₁[x₁ = 0]. o₀ ≤^{s,e}_{[1,1]} o₁`: a token of the second state variable with
the value `0` ends exactly one time unit after a token of the first with the value `1` starts. -/
def twoVarDomain : Domain where
  vars := [alternating, alternating]
  rules := [⟨none, [⟨[⟨0, 0, 1⟩, ⟨1, 1, 0⟩], [.interval 0 .start 1 .finish exactlyOne]⟩]⟩]

example : twoVarDomain.WellFormed := by
  intro R hR
  simp only [twoVarDomain, List.mem_singleton] at hR
  subst hR
  simp [Domain.IsQuantifier, twoVarDomain, alternating, Atom.names]

/-- The timeline `(0, 1)(1, 1)` for the first state variable and `(0, 2)(1, 1)` for the others. -/
def twoTimelines : ℕ → Timeline
  | 0 => early
  | _ + 1 => [(0, 2), (1, 1)]

/-- `twoTimelines` is a future plan of `twoVarDomain`: the token with the value `1` of the first
timeline starts at `1`, and the token with the value `0` of the second ends at `2`. -/
example : twoVarDomain.HasFuturePlan := by
  refine ⟨twoTimelines, fun x X hX ↦ ?_, fun R hR ↦ ?_⟩
  · rcases x with _ | _ | x
    · simp only [twoVarDomain, List.getElem?_cons_zero, Option.some.injEq] at hX
      subst hX
      refine ⟨by simp [twoTimelines, early], ?_, by simp [twoTimelines, early, alternating]⟩
      intro t ht
      simp only [twoTimelines, early, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact ⟨positive, rfl, by norm_num [positive, Intv.toSet]⟩
    · simp [twoVarDomain] at hX
      subst hX
      refine ⟨by simp [twoTimelines], ?_, by simp [twoTimelines, alternating]⟩
      intro t ht
      simp only [twoTimelines, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact ⟨positive, rfl, by norm_num [positive, Intv.toSet]⟩
    · simp [twoVarDomain] at hX
  · simp only [twoVarDomain, List.mem_singleton] at hR
    subst hR
    refine ⟨_, List.mem_singleton_self _, fun o ↦ if o = 0 then (0, 1) else (1, 0), ?_, ?_, ?_⟩
    · intro o
      dsimp only
      split_ifs <;> simp [twoVarDomain, twoTimelines, early]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [twoTimelines, early]
    · intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      norm_num [Atom.Holds, eventTime, Timeline.time, twoTimelines, early, exactlyOne,
        Intv.toSet]

/-- The trigger rule `o₀[x₀ = 1] → ∃ o₁[x₁ = 1]. ⊤`, whose quantified token belongs to the second
state variable. -/
def crossAnswer : Rule where
  trigger := some ⟨0, 0, 1⟩
  disjuncts := [⟨[⟨1, 1, 1⟩], []⟩]

/-- With `(0, 1)(1, 1)` for both state variables, the token with the value `1` of the second starts
exactly when the one of the first does, so `crossAnswer` holds under the future semantics. -/
example : crossAnswer.HoldsFuture twoVarDomain fun _ ↦ early := by
  intro i hi
  have hi₁ : i = 1 := by
    rcases i with _ | _ | i <;> simp [early] at hi ⊢
  subst hi₁
  refine ⟨_, List.mem_singleton_self _, fun o ↦ if o = 0 then (0, 1) else (1, 1), ?_, rfl,
    ⟨fun q hq ↦ ?_, by simp⟩, fun q hq ↦ ?_⟩
  · intro o
    dsimp only
    split_ifs <;> simp [twoVarDomain, early]
  · rw [List.mem_singleton] at hq
    subst hq
    simp [early]
  · rw [List.mem_singleton] at hq
    subst hq
    simp [eventTime]

/-- The timeline `(0, 1)(1, 1)` for the first state variable and `(1, 1)(0, 1)` for the others. -/
def earlyWitness : ℕ → Timeline
  | 0 => early
  | _ + 1 => [(1, 1), (0, 1)]

/-- With `(1, 1)(0, 1)` for the second state variable, its only token with the value `1` starts
before the token with the value `1` of the first, so `crossAnswer` fails under the future
semantics. -/
example : ¬ crossAnswer.HoldsFuture twoVarDomain earlyWitness := by
  intro h
  obtain ⟨E, hE, asg, -, h₀, ⟨hq, -⟩, hf⟩ := h 1 rfl
  simp only [crossAnswer, List.mem_singleton] at hE
  subst hE
  obtain ⟨h₁, hv⟩ := hq ⟨1, 1, 1⟩ (List.mem_singleton_self _)
  have hs := hf ⟨1, 1, 1⟩ (List.mem_singleton_self _)
  rcases hk : (asg 1).2 with _ | _ | k
  · simp only [eventTime, h₀, h₁, hk, Timeline.time, earlyWitness, early] at hs
    norm_num at hs
  · simp [hk, earlyWitness] at hv
  · simp [hk, earlyWitness] at hv

/-! ### Well-formedness and degenerate domains -/

/-- A trigger rule whose atom names the trigger `o₀` free is well formed. -/
example : (⟨[alternating], [answerAfterOne]⟩ : Domain).WellFormed := by
  intro R hR
  rw [List.mem_singleton] at hR
  subst hR
  simp [answerAfterOne, Domain.IsQuantifier, alternating, Atom.names]

/-- The trigger rule `o₀[x = 1] → ∃ o₁[x = 0]. o₂ ≤^{s,s}_{[1,1]} o₁`, in which `o₂`, neither the
trigger nor quantified, occurs free. -/
def freeInTrigger : Rule where
  trigger := some ⟨0, 0, 1⟩
  disjuncts := [⟨[⟨1, 0, 0⟩], [.interval 2 .start 1 .start exactlyOne]⟩]

example : ¬ (⟨[alternating], [freeInTrigger]⟩ : Domain).WellFormed := by
  intro h
  obtain ⟨-, h⟩ := h _ (List.mem_singleton_self _)
  obtain ⟨-, h⟩ := h _ (List.mem_singleton_self _)
  rcases h _ (List.mem_singleton_self _) 2 (by simp [Atom.names]) with ⟨q, hq, h₂⟩ | ⟨q, hq, h₂⟩
  · rw [List.mem_singleton] at hq
    subst hq
    simp at h₂
  · simp only [freeInTrigger, Option.mem_def, Option.some.injEq] at hq
    subst hq
    simp at h₂

/-- The trigger-less rule `⊤ → ∃ o₀[x = 1]. o₀ ≤^{s,s}_{[1,1]} o₁`, in which `o₁` occurs free. -/
def freeInTriggerless : Rule where
  trigger := none
  disjuncts := [⟨[⟨0, 0, 1⟩], [.interval 0 .start 1 .start exactlyOne]⟩]

example : ¬ (⟨[alternating], [freeInTriggerless]⟩ : Domain).WellFormed := by
  intro h
  obtain ⟨-, h⟩ := h _ (List.mem_singleton_self _)
  obtain ⟨-, h⟩ := h _ (List.mem_singleton_self _)
  rcases h _ (List.mem_singleton_self _) 1 (by simp [Atom.names]) with ⟨q, hq, h₁⟩ | ⟨q, hq, -⟩
  · rw [List.mem_singleton] at hq
    subst hq
    simp at h₁
  · simp [freeInTriggerless] at hq

/-- A quantifier with a value outside the domain of its state variable is not well formed. -/
example : ¬ (⟨[alternating], [⟨none, [⟨[⟨0, 0, 2⟩], []⟩]⟩]⟩ : Domain).WellFormed := by
  intro h
  obtain ⟨-, h⟩ := h _ (List.mem_singleton_self _)
  obtain ⟨hq, -⟩ := h _ (List.mem_singleton_self _)
  obtain ⟨X, hX, h₂⟩ := hq _ (List.mem_singleton_self _)
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hX
  subst hX
  simp [alternating] at h₂

/-- The interval `[1, 1]` of `answerAfterOne` is not in `Intv_(0,∞)`. -/
example : ¬ (⟨[alternating], [answerAfterOne]⟩ : Domain).IntervalsInZeroInf := by
  rintro ⟨-, h⟩
  have := h answerAfterOne (List.mem_singleton_self _) _ (List.mem_singleton_self _) _
    (List.mem_singleton_self _)
  simp [Atom.intv, exactlyOne, Intv.InZeroInf] at this

/-- A state variable with an empty domain has no timeline, so its domain has no future plan. -/
example : ¬ (⟨[⟨[], []⟩], []⟩ : Domain).HasFuturePlan := by
  rintro ⟨tl, h, -⟩
  obtain ⟨hne, hdur, -⟩ := h 0 _ rfl
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨I, hI, -⟩ := hdur t ht
  simp at hI

/-- A trigger-less rule with no existential statement fails, so its domain has no future plan. -/
example : ¬ (⟨[alternating], [⟨none, []⟩]⟩ : Domain).HasFuturePlan := by
  rintro ⟨tl, -, h⟩
  obtain ⟨E, hE, -⟩ := h _ (List.mem_singleton_self _)
  simp at hE

/-! ### Coding -/

/-- The coding of domains exposes their state variables primitively recursively. -/
example : Primrec Domain.vars := Primrec.fst.comp (Primrec.of_equiv (e := Domain.equivProd))

example (P : Domain) : Encodable.decode (Encodable.encode P) = some P := Encodable.encodek P

end CSLibExtTest.Planning.TimelineBased
