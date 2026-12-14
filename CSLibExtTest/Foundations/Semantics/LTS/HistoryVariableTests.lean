/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.HistoryVariable

@[expose] public section

namespace Cslib.AbadiLamportTests

open Cslib.AbadiLamport

/-- The counter specification: no visible component, an internal natural number that starts at `0`
and increases by `1` at each step, with every behavior allowed. -/
abbrev counterStates : Set (Unit × ℕ) := Set.univ

/-- The counter starts at `0`. -/
def counterInitial : Set counterStates := {s | s.1.2 = 0}

/-- The counter's next-state relation: add `1`. -/
def counterNext (s t : counterStates) : Prop := t.1.2 = s.1.2 + 1

/-- The counter with a history variable: the internal state is the counter together with its
previous value, which is `0` at the start. -/
abbrev historyStates : Set (Unit × (ℕ × ℕ)) := Set.univ

/-- The counter with its history starts at `(0, 0)`. -/
def historyInitial : Set historyStates := {x | x.1.2 = (0, 0)}

/-- A step adds `1` to the counter and records the old counter value as the history. -/
def historyNext (x y : historyStates) : Prop :=
  y.1.2.1 = x.1.2.1 + 1 ∧ y.1.2.2 = x.1.2.1

/-- Recording the previous value of the counter adds a history variable to the counter. -/
theorem counter_addsHistoryVariable :
    AddsHistoryVariable counterStates counterInitial counterNext Set.univ
      historyStates historyInitial historyNext Set.univ where
  forget_mem _ _ := trivial
  initial_iff s := by
    refine ⟨fun hs => ⟨⟨((), (0, 0)), trivial⟩, rfl, ?_⟩, ?_⟩
    · exact Prod.ext rfl (by simpa [forgetHistory] using hs.symm)
    · rintro ⟨x, hx, hxs⟩
      have h1 : x.1.2 = (0, 0) := hx
      have h2 : s.1.2 = x.1.2.1 := congrArg Prod.snd hxs.symm
      simp [counterInitial, h2, h1]
  step x y hxy := by
    right
    refine ⟨⟨(x.1.1, x.1.2.1), trivial⟩, ⟨(y.1.1, y.1.2.1), trivial⟩, rfl, rfl, ?_⟩
    exact hxy.1
  simulate s t hst x hx := by
    have h2 : x.1.2.1 = s.1.2 := congrArg Prod.snd hx
    refine ⟨⟨(t.1.1, (t.1.2, x.1.2.1)), trivial⟩, rfl, ?_, rfl⟩
    show t.1.2 = x.1.2.1 + 1
    rw [h2]
    exact hst
  behaviors σ := by
    refine ⟨fun _ => ⟨fun i => ⟨forgetHistory (σ i).1, trivial⟩, trivial, fun _ => rfl⟩, ?_⟩
    rintro -
    trivial

/-- A relation that adds `2` to the counter at a step does not simulate a step of the counter, so
`H3` fails: it does not add a history variable. -/
def skipNext (x y : historyStates) : Prop :=
  y.1.2.1 = x.1.2.1 + 2 ∧ y.1.2.2 = x.1.2.1

theorem not_addsHistoryVariable_skipNext :
    ¬ AddsHistoryVariable counterStates counterInitial counterNext Set.univ
      historyStates historyInitial skipNext Set.univ := by
  intro h
  have hxy : skipNext ⟨((), (0, 0)), trivial⟩ ⟨((), (2, 0)), trivial⟩ := ⟨rfl, rfl⟩
  rcases h.step _ _ hxy with heq | ⟨s, t, hs, ht, hst⟩
  · simp [forgetHistory] at heq
  · have h1 : s.1.2 = 0 := congrArg Prod.snd hs
    have h2 : t.1.2 = 2 := congrArg Prod.snd ht
    have h3 : t.1.2 = s.1.2 + 1 := hst
    omega

end Cslib.AbadiLamportTests
