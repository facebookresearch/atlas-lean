/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.OneCounterAutomaton

/-! # Tests for one-counter automata and nets -/

open Cslib Cslib.Automata Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability.OneCounterAutomaton

private def net (finalCounter : ℕ) : OneCounterAutomaton Unit Bool where
  initial := (false, 3)
  final := (true, finalCounter)
  updates := {(false, none, true, -2)}
  zeroTests := ∅

private theorem net_step (k : ℕ) : (net k).toEpsilonNA.Tr (false, 3) none (true, 1) :=
  ((net k).tr_iff).mpr (Or.inl ⟨-2, by simp [net], by decide⟩)

example (m : ℕ) : ¬(net 1).toEpsilonNA.Tr (false, 0) none (true, m) := by
  rw [(net 1).tr_iff]
  simp [net]

example (m : ℕ) : ¬(net 1).toEpsilonNA.Tr (false, 1) none (true, m) := by
  rw [(net 1).tr_iff]
  simp [net]

-- The decrement reaches counter one, and its empty input trace is accepted.
example : ([] : List Unit) ∈ Acceptor.language (net 1).toEpsilonNA :=
  ((net 1).mem_language_iff).mpr ⟨[none], rfl, LTS.MTr.single _ (net_step 1)⟩

-- The very same transition cannot accept at the right state with the wrong counter.
example : ([] : List Unit) ∉ Acceptor.language (net 0).toEpsilonNA := by
  intro h
  obtain ⟨labels, -, hr⟩ := ((net 0).mem_language_iff).mp h
  cases labels with
  | nil => exact (by decide : false ≠ true) (congrArg Prod.fst (LTS.MTr.nil_eq _ hr))
  | cons a labels =>
    obtain ⟨⟨r, m⟩, hfirst, hrest⟩ := LTS.MTr.cons_iff.mp hr
    have he : a = none ∧ r = true ∧ m = 1 := by
      have ht := ((net 0).tr_iff).mp hfirst
      simp [net, Prod.mk.injEq] at ht
      obtain ⟨⟨ha, hq⟩, hm⟩ := ht
      exact ⟨ha, hq, by omega⟩
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases labels with
    | nil => exact (by decide : (1 : ℕ) ≠ 0) (congrArg Prod.snd (LTS.MTr.nil_eq _ hrest))
    | cons b labels =>
      obtain ⟨⟨r, m⟩, hnext, -⟩ := LTS.MTr.cons_iff.mp hrest
      simpa [net] using ((net 0).tr_iff).mp hnext

private def tester : OneCounterAutomaton Unit Bool where
  initial := (false, 0)
  final := (true, 0)
  updates := ∅
  zeroTests := {(false, some (), true)}

private theorem zero_test_at_zero : tester.toEpsilonNA.Tr (false, 0) (some ()) (true, 0) := by
  exact tester.tr_iff.mpr (Or.inr ⟨by simp [tester], rfl, rfl⟩)

example : [()] ∈ Acceptor.language tester.toEpsilonNA :=
  tester.mem_language_iff.mpr ⟨[some ()], rfl, LTS.MTr.single _ zero_test_at_zero⟩

example : ¬(net 0).toEpsilonNA.Tr (false, 0) (some ()) (true, 0) := by
  rw [(net 0).tr_iff]
  simp [net]

example (m : ℕ) : ¬tester.toEpsilonNA.Tr (false, 1) (some ()) (true, m) := by
  rw [tester.tr_iff]
  simp [tester]

example : ¬tester.IsNet := by
  rw [tester.isNet_iff]
  simp [tester]

-- Client: allowing any final counter admits this run, and the new machine is still a net.
example : ((net 0).withFinalStates {true}).IsNet :=
  ((net 0).withFinalStates_isNet_iff _).mpr ((net 0).isNet_iff.mpr rfl)

example : ([] : List Unit) ∈ Acceptor.language ((net 0).withFinalStates {true}).toEpsilonNA :=
  ((net 0).mem_language_withFinalStates_iff {true}).mpr
    ⟨true, by simp, 1, [none], rfl, LTS.MTr.single _ (net_step 0)⟩

end CSLibExtTest.Computability.Decidability.OneCounterAutomaton
