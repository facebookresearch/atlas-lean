/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusTwoNormObstructions

#print axioms Rat.minus_two_norm_obstructions_even_place_sets

open scoped IntermediateField

/-- The explicit inverse sends the obstruction sets `{2, 5}` and `{∞, 5}` to the classes of `5`
and `-5`, and the equivalence sends those classes back to the same two sets: passing from `5` to
`-5` trades the dyadic obstruction for the real place and keeps `5`. -/
example {L : Type*} [Field L] [Algebra ℚ L] (x : L) (hx : x ^ 2 = -2) :
    let N := (Units.map (@Algebra.norm ℚ ℚ⟮x⟯ _ _ ℚ⟮x⟯.algebra')).range
    let T := {s : Finset (Option Nat.Primes) // Even s.card ∧ ∀ v∈s, ∀ p : Nat.Primes,
      v = some p → p.val = 2 ∨ p.val % 8 = 5 ∨ p.val % 8 = 7}
    let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
    let p₅ : Nat.Primes := ⟨5, Nat.prime_five⟩
    let five : ℚˣ := Units.mk0 5 (by norm_num)
    ∃ (e : (ℚˣ ⧸ N) ≃ T) (s₂ sR : T), s₂.val = {some p₂, some p₅} ∧ sR.val = {none, some p₅} ∧
      e.symm s₂ = QuotientGroup.mk five ∧ e.symm sR = QuotientGroup.mk (-five) ∧
      (e (QuotientGroup.mk five)).val = {some p₂, some p₅} ∧
      (e (QuotientGroup.mk (-five))).val = {none, some p₅} := by
  intro N T p₂ p₅ five
  obtain ⟨e, -, -, -, inv, -⟩ := Rat.minus_two_norm_obstructions_even_place_sets x hx
  let s₂ : T := ⟨{some p₂, some p₅}, by decide, by
    intro v hv p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> cases hp <;> decide⟩
  let sR : T := ⟨{none, some p₅}, by decide, by
    intro v hv p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> cases hp; decide⟩
  have d₂ : (s₂.val.erase (some p₂)).eraseNone = {p₅} := by
    ext q; simp only [Finset.mem_eraseNone, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton, s₂]; grind
  have dR : (sR.val.erase (some p₂)).eraseNone = {p₅} := by
    ext q; simp only [Finset.mem_eraseNone, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton, sR]; grind
  have h₂ : e.symm s₂ = QuotientGroup.mk five := by
    rw [inv, d₂]; congr 1; ext; simp [s₂, five]; simp [p₅]
  have hR : e.symm sR = QuotientGroup.mk (-five) := by
    rw [inv, dR]; congr 1; ext; simp [sR, five]; simp [p₅]
  refine ⟨e, s₂, sR, rfl, rfl, h₂, hR, ?_, ?_⟩
  · rw [← h₂, e.apply_symm_apply]
  · rw [← hR, e.apply_symm_apply]
