/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.BlindAlternatingFiniteAutomata

/-!
# Tests for blind alternating finite automata

Both language-equivalence directions on automata accepting the word `[0, 1]` and rejecting
`[1, 1]`. The certificate branches use both head moves and require the blank tail; the PAFA
branches use communication and no communication and require a legal existential response.

Source: H. Gökalp Demirci, M. Hirvensalo, K. Reinhardt, A. C. Cem Say and
A. Yakaryılmaz, "Alternating, private alternating, and quantum alternating
realtime automata", Logical Methods in Computer Science 15(3), paper 22 (2019),
Section 3, the two definitions of BAFAs (arXiv:1407.0334v5 numbering),
doi:10.23638/LMCS-15(3:22)2019.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Automata.BlindAlternatingFiniteAutomata

open Cslib.BlindAlternatingFiniteAutomataWanted

private def certificateBAFA : BAFA 4 2 2 where
  step u σ a :=
    if u = 0 ∧ σ = Sum.inr 0 ∧ a = some 0 then {(1, 0), (1, 1)}
    else if u = 1 ∧ σ = Sum.inl 0 ∧ a = some 0 then {(2, 1)}
    else if u = 1 ∧ σ = Sum.inl 0 ∧ a = some 1 then {(2, 0)}
    else if u = 2 ∧ σ = Sum.inl 1 ∧ a = some 1 then {(3, 1)}
    else if u = 3 ∧ σ = Sum.inr 1 ∧ a = none then {(3, 0)}
    else ∅
  start := 0
  accept := {3}

private theorem certificate_accepts : AcceptsWithCertificate certificateBAFA [0, 1] [0, 1] := by
  simp [AcceptsWithCertificate, markedInput, acceptsFrom, certificateBAFA]

example : ¬ AcceptsWithCertificate certificateBAFA [0, 1] [0] := by
  simp [AcceptsWithCertificate, markedInput, acceptsFrom, certificateBAFA]

example : ¬ AcceptsWithCertificate certificateBAFA [0, 1] [0, 0] := by
  simp [AcceptsWithCertificate, markedInput, acceptsFrom, certificateBAFA]

example : ¬ AcceptsWithCertificate certificateBAFA [0, 1] [0, 1, 0] := by
  simp [AcceptsWithCertificate, markedInput, acceptsFrom, certificateBAFA]

private theorem certificate_rejects : [1, 1] ∉ language certificateBAFA := by
  rintro ⟨c, hc⟩
  by_cases h0 : c[0]? = some (0 : Fin 2)
  · simp [AcceptsWithCertificate, markedInput, acceptsFrom, certificateBAFA, h0] at hc
  · simp [AcceptsWithCertificate, markedInput, acceptsFrom, certificateBAFA, h0] at hc

example : ∃ (n m : ℕ) (P : PAFA n m 2), P.IsBlind ∧
    [0, 1] ∈ P.language ∧ [1, 1] ∉ P.language := by
  obtain ⟨n, m, P, hb, hl⟩ := (blind_alternating_private_iff 2).1 4 2 certificateBAFA
  refine ⟨n, m, P, hb, ?_, ?_⟩
  · rw [hl]
    exact ⟨[0, 1], certificate_accepts⟩
  · rw [hl]
    exact certificate_rejects

private def blindPAFA : PAFA 4 2 2 where
  stepU u e σ :=
    if u = 0 ∧ e = 0 ∧ σ = Sum.inr 0 then {(1, some 0), (1, none)}
    else if u = 1 ∧ σ = Sum.inl 0 then
      if e = 0 then {(2, some 0)} else {(2, none)}
    else if u = 2 ∧ e = 1 ∧ σ = Sum.inl 1 then {(3, none)}
    else if u = 3 ∧ e = 1 ∧ σ = Sum.inr 1 then {(3, none)}
    else ∅
  stepE e := if e = 0 then {1} else ∅
  startU := 0
  startE := 0
  accept := {3}

private theorem pafa_blind : blindPAFA.IsBlind := by
  intro u e σ u' request h
  simp only [blindPAFA] at h ⊢
  split_ifs at h <;> simp_all

private theorem pafa_accepts : blindPAFA.AcceptsWithStrategy [0, 1] (fun _ _ => 1) := by
  simp [PAFA.AcceptsWithStrategy, markedInput, PAFA.acceptsFrom, blindPAFA]

example : ¬ blindPAFA.AcceptsWithStrategy [0, 1] (fun _ _ => 0) := by
  simp [PAFA.AcceptsWithStrategy, markedInput, PAFA.acceptsFrom, blindPAFA]

private theorem pafa_rejects : [1, 1] ∉ blindPAFA.language := by
  rintro ⟨s, hs⟩
  simp [PAFA.AcceptsWithStrategy, markedInput, PAFA.acceptsFrom, blindPAFA] at hs

example : ∃ (n l : ℕ) (B : BAFA n 2 l), [0, 1] ∈ language B ∧ [1, 1] ∉ language B := by
  obtain ⟨n, l, B, hl⟩ := (blind_alternating_private_iff 2).2 4 2 blindPAFA pafa_blind
  refine ⟨n, l, B, ?_, ?_⟩
  · rw [hl]
    exact ⟨fun _ _ => 1, pafa_accepts⟩
  · rw [hl]
    exact pafa_rejects

example : ¬ ({ blindPAFA with
    stepU := fun _ _ _ => {(1, some 1)} } : PAFA 4 2 2).IsBlind := by
  intro h
  have hf := h 0 0 (Sum.inr 0) 1 1 (by simp)
  simp [blindPAFA] at hf

end CSLibExtTest.Computability.Automata.BlindAlternatingFiniteAutomata
