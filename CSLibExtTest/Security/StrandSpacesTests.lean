/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Security.StrandSpaces

/-!
# Tests for strand spaces

Two strands transmit and receive an encrypted pair. The sender's repeated transmission and the
receiver's transmission after receipt are not new origins. An empty third strand has no nodes;
giving it a copy of the sender's trace creates a second origin.
-/

namespace Cslib.Security.StrandSpaces.Tests

private inductive Role
  | sender | receiver | reserve
  deriving DecidableEq

private abbrev Message := Term Nat Nat
private abbrev nonce : Message := .text 0
private abbrev other : Message := .text 1
private abbrev ciphertext : Message := .encrypt 0 (.concat other nonce)

private abbrev sends : List (SignedTerm Nat Nat) := [.send ciphertext, .receive other, .send nonce]
private abbrev receives : List (SignedTerm Nat Nat) :=
  [.receive ciphertext, .receive other, .send ciphertext]

private abbrev toyTrace (duplicate : Bool) : Role → List (SignedTerm Nat Nat)
  | .sender => sends
  | .receiver => receives
  | .reserve => if duplicate then sends else []

private abbrev space (duplicate : Bool) : StrandSpace Nat Nat Role := ⟨toyTrace duplicate⟩

private theorem sender_length (duplicate : Bool) : ((space duplicate).trace .sender).length = 3 :=
  congrArg List.length (StrandSpace.trace_mk (toyTrace duplicate) .sender)

private theorem relay_length : ((space false).trace .receiver).length = 3 :=
  congrArg List.length (StrandSpace.trace_mk (toyTrace false) .receiver)

private theorem second_length : ((space true).trace .reserve).length = 3 :=
  congrArg List.length (StrandSpace.trace_mk (toyTrace true) .reserve)

private abbrev source (duplicate : Bool) : (space duplicate).Node :=
  ⟨.sender, (0 : Fin 3).cast (sender_length duplicate).symm⟩

private abbrev relay (i : Fin 3) : (space false).Node := ⟨.receiver, i.cast relay_length.symm⟩
private abbrev sender (i : Fin 3) : (space false).Node := ⟨.sender, i.cast (sender_length false).symm⟩
private abbrev secondSource : (space true).Node := ⟨.reserve, (0 : Fin 3).cast second_length.symm⟩

-- Descend through ciphertext and either operand of concatenation, but not into its label.
example : nonce.Subterm ciphertext := .encrypt 0 (.concat_right other (.refl nonce))
example : other.Subterm ciphertext := .encrypt 0 (.concat_left nonce (.refl other))
example : (Term.key 0 : Message).Subterm (.encrypt 0 (.key 0)) := .encrypt 0 (.refl _)

example : ¬ (Term.key 0 : Message).Subterm ciphertext := by
  simp [Term.subterm_encrypt_iff, Term.subterm_concat_iff, Term.subterm_text_iff]

private theorem source_term (duplicate : Bool) :
    (space duplicate).term (source duplicate) = .send ciphertext := by
  exact StrandSpace.term_mk_of_getElem?_eq_some rfl

private theorem relay_zero_term : (space false).term (relay 0) = .receive ciphertext := by
  exact StrandSpace.term_mk_of_getElem?_eq_some rfl

private theorem relay_one_term : (space false).term (relay 1) = .receive other := by
  exact StrandSpace.term_mk_of_getElem?_eq_some rfl

private theorem relay_two_term : (space false).term (relay 2) = .send ciphertext := by
  exact StrandSpace.term_mk_of_getElem?_eq_some rfl

private theorem sender_one_term : (space false).term (sender 1) = .receive other := by
  exact StrandSpace.term_mk_of_getElem?_eq_some rfl

private theorem sender_two_term : (space false).term (sender 2) = .send nonce := by
  exact StrandSpace.term_mk_of_getElem?_eq_some rfl

example : (space false).Communication (source false) (relay 0) := by
  rw [StrandSpace.communication_iff, source_term, relay_zero_term]

example : ¬ (space false).Communication (source false) (relay 1) := by
  simp [StrandSpace.communication_iff, source_term, relay_one_term]

example : ¬ (space false).Communication (relay 0) (source false) := by
  simp [StrandSpace.communication_iff, source_term, relay_zero_term]

-- Potential communication need not advance the index or cross a strand boundary.
example : (space false).Communication (relay 2) (relay 0) := by
  rw [StrandSpace.communication_iff, relay_two_term, relay_zero_term]

example : (space false).Next (sender 0) (sender 1) := by
  rw [StrandSpace.next_iff]
  decide

example : ¬ (space false).Next (sender 0) (sender 2) := by
  rw [StrandSpace.next_iff]
  decide

example : ¬ (space false).Next (sender 0) (relay 1) := by
  rw [StrandSpace.next_iff]
  decide

example : (space false).Precedes (sender 0) (sender 2) := by
  rw [StrandSpace.precedes_iff]
  decide

example : ¬ (space false).Precedes (sender 0) (sender 0) := by
  rw [StrandSpace.precedes_iff]
  decide

private theorem receives_nonce : (space false).Occurs nonce (relay 0) := by
  rw [StrandSpace.occurs_iff, relay_zero_term]
  exact .encrypt 0 (.concat_right other (.refl nonce))

private theorem sender_repeats : ¬ (space false).Originates nonce (sender 2) := by
  rw [StrandSpace.originates_iff, sender_two_term]
  rintro ⟨_, fresh⟩
  have hEarlier : (space false).Precedes (sender 0) (sender 2) := by
    rw [StrandSpace.precedes_iff]
    decide
  have hOccurs : (space false).Occurs nonce (sender 0) := by
    rw [StrandSpace.occurs_iff, source_term]
    exact .encrypt 0 (.concat_right other (.refl nonce))
  exact fresh _ hEarlier hOccurs

private theorem sends_after_receive : ¬ (space false).Originates nonce (relay 2) := by
  rw [StrandSpace.originates_iff, relay_two_term]
  rintro ⟨_, fresh⟩
  apply fresh (relay 0) _ receives_nonce
  rw [StrandSpace.precedes_iff]
  decide

private theorem first_sender_originates (duplicate : Bool) :
    (space duplicate).Originates nonce (source duplicate) := by
  rw [StrandSpace.originates_iff, source_term]
  refine ⟨.encrypt 0 (.concat_right other (.refl nonce)), ?_⟩
  rintro ⟨s, i⟩ h
  rw [StrandSpace.precedes_iff] at h
  exact (Nat.not_lt_zero i.val h.2).elim

private theorem no_origin_of_receive {n : (space false).Node} {a : Message}
    (h : (space false).term n = .receive a) : ¬ (space false).Originates nonce n := by
  rw [StrandSpace.originates_iff, h]
  exact id

private theorem index_cases {n : Nat} (hn : n = 3) (i : Fin n) :
    i = (0 : Fin 3).cast hn.symm ∨ i = (1 : Fin 3).cast hn.symm ∨ i = (2 : Fin 3).cast hn.symm := by
  have hi : i.val < 3 := (i.cast hn).isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

example : (space false).UniquelyOriginating nonce := by
  rw [StrandSpace.uniquely_originating_iff]
  refine ⟨source false, first_sender_originates false, ?_⟩
  rintro ⟨s, i⟩ h
  cases s with
  | sender =>
    rcases index_cases (sender_length false) i with rfl | rfl | rfl
    · rfl
    · exact (no_origin_of_receive sender_one_term h).elim
    · exact (sender_repeats h).elim
  | receiver =>
    rcases index_cases relay_length i with rfl | rfl | rfl
    · exact (no_origin_of_receive relay_zero_term h).elim
    · exact (no_origin_of_receive relay_one_term h).elim
    · exact (sends_after_receive h).elim
  | reserve =>
    have empty : ((space false).trace .reserve).length = 0 :=
      congrArg List.length (StrandSpace.trace_mk (toyTrace false) .reserve)
    exact Fin.elim0 (i.cast empty)

example : ¬ (space true).UniquelyOriginating nonce := by
  rw [StrandSpace.uniquely_originating_iff]
  rintro ⟨n, _, unique⟩
  have hSecond : (space true).Originates nonce secondSource := by
    have hTerm : (space true).term secondSource = .send ciphertext :=
      StrandSpace.term_mk_of_getElem?_eq_some rfl
    rw [StrandSpace.originates_iff, hTerm]
    refine ⟨.encrypt 0 (.concat_right other (.refl nonce)), ?_⟩
    rintro ⟨s, i⟩ h
    rw [StrandSpace.precedes_iff] at h
    exact (Nat.not_lt_zero i.val h.2).elim
  have heq := (unique _ (first_sender_originates true)).trans (unique _ hSecond).symm
  cases heq

example : ¬ (StrandSpace.mk (fun _ : Unit => []) : StrandSpace Nat Nat Unit).UniquelyOriginating
    nonce := by
  rw [StrandSpace.uniquely_originating_iff]
  rintro ⟨⟨s, i⟩, _, _⟩
  have empty : ((StrandSpace.mk (fun _ : Unit => []) : StrandSpace Nat Nat Unit).trace s).length =
      0 := congrArg List.length (StrandSpace.trace_mk (fun _ : Unit => []) s)
  exact Fin.elim0 (i.cast empty)

end Cslib.Security.StrandSpaces.Tests
