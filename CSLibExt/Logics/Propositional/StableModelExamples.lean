/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs

/-!
# Stable models of self-negation and mutual negation

For a negative self-loop, forming the reduct makes the head true exactly when it is absent
from the proposed interpretation. Two distinct atoms under mutual default negation instead
admit two interpretations, each containing precisely one atom.

Source: M. Gelfond and V. Lifschitz, *The Stable Model Semantics for Logic Programming*,
ICLP/SLP 1988, §§2–3.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

open Cslib.Algorithms.SAT.Horn

-- For a list of facts the forward-chaining operator is constant: just collect the heads.
private theorem close_facts (heads : List ℕ) :
    close (heads.map fun a ↦ [(a, true)]) ∅ = heads.toFinset := by
  have step (S : Finset ℕ) : derive (heads.map fun a ↦ [(a, true)]) S = heads.toFinset := by
    ext x
    simp [mem_derive]
  exact Finset.Subset.antisymm (close_subset (Finset.empty_subset _) (by rw [step]))
    (step _ ▸ derive_close_subset _ _)

private theorem no_self (p : ℕ) : ¬ ∃ M, IsStableModel [(p, [], [p])] M := by
  rintro ⟨M, h⟩
  have c₀ : close [] ∅ = ∅ := close_facts []
  have c₁ : close [[(p, true)]] ∅ = {p} := by simpa using close_facts [p]
  unfold IsStableModel at h
  by_cases hp : p ∈ M
  · have eq : ∅ = M := by simpa [reduct, hp, c₀] using h
    simp [← eq] at hp
  · have eq : {p} = M := by simpa [reduct, hp, c₁] using h
    exact hp (by simp [← eq])

private theorem mutual_negation (p q : ℕ) (hpq : p ≠ q) (M : Finset ℕ) :
    IsStableModel [(p, [], [q]), (q, [], [p])] M ↔ M = {p} ∨ M = {q} := by
  have c₀ : close [] ∅ = ∅ := close_facts []
  have c₁ (a : ℕ) : close [[(a, true)]] ∅ = {a} := by simpa using close_facts [a]
  have c₂ : close [[(p, true)], [(q, true)]] ∅ = {p, q} := by simpa using close_facts [p, q]
  let program : StableModelExistenceInstance := [(p, [], [q]), (q, [], [p])]
  change close (reduct program M) ∅ = M ↔ _
  by_cases hp : p ∈ M <;> by_cases hq : q ∈ M
  · rw [show close (reduct program M) ∅ = ∅ by simp [program, reduct, hp, hq, c₀]]
    constructor
    · rintro rfl; simp at hp
    · rintro (rfl | rfl) <;> simp_all
  · rw [show close (reduct program M) ∅ = {p} by simp [program, reduct, hp, hq, c₁]]
    constructor
    · exact fun h ↦ Or.inl h.symm
    · rintro (rfl | rfl) <;> simp_all
  · rw [show close (reduct program M) ∅ = {q} by simp [program, reduct, hp, hq, c₁]]
    constructor
    · exact fun h ↦ Or.inr h.symm
    · rintro (rfl | rfl) <;> simp_all
  · rw [show close (reduct program M) ∅ = {p, q} by simp [program, reduct, hp, hq, c₂]]
    constructor
    · rintro rfl; simp at hp
    · rintro (rfl | rfl) <;> simp_all

/-- The program `p ← not p` has no stable model. For distinct atoms `p` and `q`, the
program `p ← not q, q ← not p` has exactly the singleton stable models `{p}` and `{q}`. -/
theorem stableModels_self_and_mutual_negation (p q : ℕ) (hpq : p ≠ q) :
    (¬ ∃ M, IsStableModel [(p, [], [p])] M) ∧
      ∀ M, IsStableModel [(p, [], [q]), (q, [], [p])] M ↔ M = {p} ∨ M = {q} :=
  ⟨no_self p, mutual_negation p q hpq⟩

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence
