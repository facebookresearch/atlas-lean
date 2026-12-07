/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommaSequenceCommaTerminatingIffNoCycle

/-!
# Tests for comma termination and reduced digraph cycles

A positive base-three sequence terminates after a successor step. A binary sequence starting
at five is infinite, and the reduced binary graph has a cycle. The general theorem also
turns the presence of a cycle into the existence of a nonterminating positive start.

## References

* Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
  Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
  Proposition 11 (`jis-2025-25.5.5-prop-11`).
-/

namespace MathlibExtTest.NumberTheory.CommaSequenceCommaTerminatingIffNoCycle

open MetaMathlibExt

public section

private theorem ternary_start_terminates : IsCommaTerminating 3 3 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨a, _, _, ha, hs⟩
  have h₁ := hs 1 (by decide)
  rw [ha] at h₁
  obtain ⟨y, hy, hm, _⟩ := h₁
  have hc : ∀ y : Fin 3, IsCommaCandidate 3 3 y → y.val = 1 := by
    unfold IsCommaCandidate commaMsd
    decide
  have ha₂ : a 2 = 4 := by simpa [hc y hy] using hm
  have h₂ := hs 2 (by decide)
  rw [ha₂] at h₂
  have ht : IsCommaTerminal 3 4 := by
    unfold IsCommaTerminal IsCommaCandidate commaMsd
    decide
  exact h₂.not_isCommaTerminal ht

private theorem binary_start_infinite :
    IsInfiniteCommaSeq 2 5 (fun n => 4 + 2 * n - n % 2) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro n hn
  rw [isCommaSucc_two_iff]
  dsimp
  omega

private theorem binary_four_steps (n t : ℕ) (hn : n % 2 = 1) :
    Relation.ReflTransGen (IsCommaSucc 2) n (n + 4 * t) := by
  induction t with
  | zero => simpa using Relation.ReflTransGen.refl (a := n) (r := IsCommaSucc 2)
  | succ t ih =>
    have h₁ : IsCommaSucc 2 (n + 4 * t) (n + 4 * t + 3) := by
      rw [isCommaSucc_two_iff]
      omega
    have h₂ : IsCommaSucc 2 (n + 4 * t + 3) (n + 4 * (t + 1)) := by
      rw [isCommaSucc_two_iff]
      omega
    exact (ih.tail h₁).tail h₂

private theorem binary_loop : commaReducedGraphEdge 2 (1, 1, 0) (1, 1, 0) := by
  rw [commaReducedGraphEdge_two_iff]
  refine ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, 2, ?_⟩
  intro k hk
  have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have he : k = (k - 2) + 2 := by omega
    conv_lhs => rw [he, Nat.pow_add]
    simp only [Nat.reducePow]
    omega
  have hpos : 0 < 2 ^ (k - 2) := Nat.pow_pos (by decide)
  have hp := binary_four_steps (2 ^ k - 1) (2 ^ (k - 2)) (by omega)
  have he : 2 ^ k - 1 + 4 * 2 ^ (k - 2) = 2 ^ (k + 1) - 1 := by
    rw [Nat.pow_succ]
    omega
  rw [he] at hp
  rw [commaIntervalStep_iff]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simpa using hp
  · intro m hm
    rw [isCommaSucc_two_iff] at hm
    have hp' : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    dsimp at hm ⊢
    omega

example : IsCommaTerminating 3 3 := ternary_start_terminates

example : ¬ IsCommaTerminating 2 5 := by
  intro h
  exact h.2.2 ⟨_, binary_start_infinite⟩

example : Relation.TransGen (commaReducedGraphEdge 2) (1, 1, 0) (1, 1, 0) :=
  .single binary_loop

example (b : ℕ) (hb : 2 ≤ b) (x : ℕ × ℕ × ℕ)
    (hcycle : Relation.TransGen (commaReducedGraphEdge b) x x) :
    ∃ v, 0 < v ∧ ¬ IsCommaTerminating b v := by
  classical
  by_contra! h
  exact (commaTerminating_iff_no_cycle b hb).1 h ⟨x, hcycle⟩

example (h : ¬ ∃ x, Relation.TransGen (commaReducedGraphEdge 3) x x) :
    IsCommaTerminating 3 27 :=
  (commaTerminating_iff_no_cycle 3 (by decide)).2 h 27 (by decide)

end

end MathlibExtTest.NumberTheory.CommaSequenceCommaTerminatingIffNoCycle
