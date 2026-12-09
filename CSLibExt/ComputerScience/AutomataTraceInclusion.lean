/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.UntimedAutomaton
public import Mathlib.Data.Seq.Defs

import Mathlib.Data.Seq.Basic

/-!
# Moves and finite traces through single-sequence fragments

Execution fragments record an initial state and a sequence of action–next-state pairs.
Moves and finite traces are characterized by fragments with finite action sequences.

Source: N. Lynch and F. Vaandrager, "Forward and backward simulations, Part I: Untimed systems",
Information and Computation 121(2):214–233, 1995, Section 2.1 of the author version dated
October 31, 1994, https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf.
-/

@[expose] public section

namespace Cslib.LTS.UntimedAutomaton

open Stream' (Seq)

/-- An execution fragment in single-sequence form: an initial state followed by a finite or
infinite sequence of action–next-state pairs. The label `none` is the internal action and
`some a` the external action `a`, as in `UntimedAutomaton`. -/
structure Fragment (State Action : Type*) where
  first : State
  steps : Seq (Option Action × State)

/-- The states of a fragment: its initial state followed by the state of each pair. -/
def Fragment.states {State Action : Type*} (f : Fragment State Action) : Seq State :=
  Seq.cons f.first (Seq.map Prod.snd f.steps)

/-- The action labels of a fragment, in their original order. -/
def Fragment.actions {State Action : Type*} (f : Fragment State Action) :
    Seq (Option Action) :=
  Seq.map Prod.fst f.steps

/-- A fragment ends at `s` if it is finite and its last state is `s`; with no actions, its last
state is its initial state. -/
def Fragment.EndsAt {State Action : Type*} (f : Fragment State Action) (s : State) : Prop :=
  ∃ n : ℕ, f.states.get? n = some s ∧ f.steps.get? n = none

/-- `f` is a fragment of the untimed automaton `A` when each of its pairs `(a, t)`, following
the state `s`, is a transition `s --a--> t` of `A`. -/
def IsFragment {State Action : Type*} (A : UntimedAutomaton State Action)
    (f : Fragment State Action) : Prop :=
  ∀ (i : ℕ) (s t : State) (a : Option Action),
    f.states.get? i = some s → f.steps.get? i = some (a, t) → A.toLTS.Tr s a t

private theorem endsAt_unique {State Action : Type*} (f : Fragment State Action)
    {s t : State} (hs : f.EndsAt s) (ht : f.EndsAt t) : s = t := by
  obtain ⟨n, hn, hstop⟩ := hs
  obtain ⟨m, hm, hstop'⟩ := ht
  rcases lt_trichotomy n m with h | rfl | h
  · cases m with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ m =>
      have hnone := f.steps.le_stable (Nat.le_of_lt_succ h) hstop
      simp [Fragment.states, hnone] at hm
  · exact Option.some.inj (hn.symm.trans hm)
  · cases n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n =>
      have hnone := f.steps.le_stable (Nat.le_of_lt_succ h) hstop'
      simp [Fragment.states, hnone] at hn

private theorem fragment_of_mTr {State Action : Type*} (A : UntimedAutomaton State Action)
    {s t : State} {labels : List (Option Action)} (h : A.toLTS.MTr s labels t) :
    ∃ f : Fragment State Action,
      A.IsFragment f ∧ f.first = s ∧ f.EndsAt t ∧ f.actions = Seq.ofList labels := by
  induction h with
  | @refl s =>
    refine ⟨⟨s, Seq.nil⟩, ?_, rfl, ⟨0, rfl, rfl⟩, rfl⟩
    intro i r t a _ hstep
    simp at hstep
  | @stepL r a s labels t htr _ ih =>
    obtain ⟨f, hf, hfirst, ⟨n, hn, hstop⟩, ha⟩ := ih
    refine ⟨⟨r, Seq.cons (a, f.first) f.steps⟩, ?_, rfl, ?_, ?_⟩
    · intro i u v b hstate hstep
      cases i with
      | zero =>
        simp [Fragment.states] at hstate
        simp only [Seq.get?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        subst u
        simpa [hfirst] using htr
      | succ i =>
        apply hf i u v b
        · simpa [Fragment.states] using hstate
        · simpa using hstep
    · refine ⟨n + 1, ?_, ?_⟩
      · simpa [Fragment.states] using hn
      · simpa using hstop
    · simpa [Fragment.actions, Seq.ofList_cons] using congrArg (Seq.cons a) ha

private theorem mTr_of_fragment {State Action : Type*} (A : UntimedAutomaton State Action)
    {labels : List (Option Action)} (f : Fragment State Action) (hf : A.IsFragment f)
    (ha : f.actions = Seq.ofList labels) :
    ∃ t : State, f.EndsAt t ∧ A.toLTS.MTr f.first labels t := by
  induction labels generalizing f with
  | nil =>
    have hnil : f.steps = Seq.nil := by
      apply Seq.get?_zero_eq_none.mp
      have h := congrArg (fun xs => xs.get? 0) ha
      simpa [Fragment.actions] using h
    refine ⟨f.first, ⟨0, rfl, ?_⟩, .refl⟩
    simp [hnil]
  | cons a labels ih =>
    rcases f with ⟨s, steps⟩
    cases steps using Stream'.Seq.recOn with
    | nil => simp [Fragment.actions] at ha
    | cons pair steps =>
      rcases pair with ⟨b, u⟩
      have hcons : b = a ∧ Seq.map Prod.fst steps = Seq.ofList labels := by
        simpa [Fragment.actions, Seq.ofList_cons] using ha
      rcases hcons with ⟨rfl, hlabels⟩
      have htail : A.IsFragment (⟨u, steps⟩ : Fragment State Action) := by
        intro i r t b hstate hstep
        apply hf (i + 1) r t b
        · simpa [Fragment.states] using hstate
        · simpa using hstep
      obtain ⟨t, ⟨n, hn, hstop⟩, hm⟩ := ih ⟨u, steps⟩ htail hlabels
      refine ⟨t, ⟨n + 1, ?_, ?_⟩, .stepL (hf 0 s u b rfl rfl) hm⟩
      · simpa [Fragment.states] using hn
      · simpa using hstop

/-- **Moves and finite traces through single-sequence fragments.** For an untimed automaton `A`:
* `A.Move s β t` holds exactly when some finite fragment of `A` starts at `s`, ends at `t`, and
  has action labels `labels` with `labels.reduceOption = β`;
* `β` is a finite trace of `A` exactly when some finite fragment of `A` starts in a start state
  and has action labels `labels` with `labels.reduceOption = β`.

Source: N. Lynch and F. Vaandrager, "Forward and backward simulations, Part I: Untimed systems",
Information and Computation 121(2):214–233, 1995, Section 2.1 of the author version dated
October 31, 1994, https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf. -/
public theorem move_and_finiteTraces_iff_fragment {State Action : Type*}
    (A : UntimedAutomaton State Action) :
    (∀ (s t : State) (β : List Action), A.Move s β t ↔
      ∃ (f : Fragment State Action) (labels : List (Option Action)),
        A.IsFragment f ∧ f.first = s ∧ f.EndsAt t ∧ f.actions = Seq.ofList labels ∧
          labels.reduceOption = β) ∧
    (∀ β : List Action, β ∈ A.finiteTraces ↔
      ∃ (f : Fragment State Action) (labels : List (Option Action)),
        A.IsFragment f ∧ f.first ∈ A.start ∧ f.actions = Seq.ofList labels ∧
          labels.reduceOption = β) := by
  constructor
  · intro s t β
    rw [A.move_iff_exists_mTr]
    constructor
    · rintro ⟨labels, hβ, hm⟩
      obtain ⟨f, hf, hs, ht, ha⟩ := fragment_of_mTr A hm
      exact ⟨f, labels, hf, hs, ht, ha, hβ⟩
    · rintro ⟨f, labels, hf, hs, ht, ha, hβ⟩
      obtain ⟨u, hu, hm⟩ := mTr_of_fragment A f hf ha
      have hut := endsAt_unique f hu ht
      exact ⟨labels, hβ, hs ▸ hut ▸ hm⟩
  · intro β
    rw [A.mem_finiteTraces_iff]
    constructor
    · rintro ⟨s, hs, t, labels, hβ, hm⟩
      obtain ⟨f, hf, hfirst, _, ha⟩ := fragment_of_mTr A hm
      exact ⟨f, labels, hf, hfirst ▸ hs, ha, hβ⟩
    · rintro ⟨f, labels, hf, hs, ha, hβ⟩
      obtain ⟨t, _, hm⟩ := mTr_of_fragment A f hf ha
      exact ⟨f.first, hs, t, labels, hβ, hm⟩

end Cslib.LTS.UntimedAutomaton
