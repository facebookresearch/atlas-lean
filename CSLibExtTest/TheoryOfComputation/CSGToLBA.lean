/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.CSGToLBA

/-!
# Tests for the context-sensitive-grammar-to-LBA theorem

The theorem is applied to the `aⁿbⁿcⁿ` grammar and to the sole-rule grammar
`S → true`, at the lowest universe, and the resulting automata are checked
on concrete words in both directions: generated words are accepted, a word
outside the language is rejected, and the input embedding keeps distinct
letters apart.
-/

namespace Cslib.CSGToLBATests

open Cslib.Language Cslib.CSGToLBAWanted

private instance : Fintype ABC where
  elems := {ABC.a, ABC.b, ABC.c}
  complete := by intro x; cases x <;> simp

/-- The `aⁿbⁿcⁿ` grammar has an LBA that accepts `abc` and `aabbcc`, rejects
`aabbc`, and reads `a` and `b` as different tape symbols. -/
example : ∃ (Sigma : Type) (_ : DecidableEq Sigma) (_ : Finite Sigma) (emb : ABC → Sigma),
    emb ABC.a ≠ emb ABC.b ∧
    ∃ (Q : Type) (_ : Finite Q) (M : LinearBoundedAutomaton Q Sigma),
      M.Accepts ([ABC.a, ABC.b, ABC.c].map emb) ∧
      M.Accepts ([ABC.a, ABC.a, ABC.b, ABC.b, ABC.c, ABC.c].map emb) ∧
      ¬ M.Accepts ([ABC.a, ABC.a, ABC.b, ABC.b, ABC.c].map emb) := by
  obtain ⟨Sigma, hd, hf, emb, hinj, Q, hQ, M, hM⟩ :=
    csg_implies_lba abcGrammar abcGrammar_contextSensitive
  refine ⟨Sigma, hd, hf, emb, fun h => absurd (hinj h) (by decide), Q, hQ, M, ?_, ?_, ?_⟩
  · have h := abc_mem
    rw [hM] at h
    obtain ⟨_, rfl, h⟩ := h
    exact h
  · have h := aabbcc_mem
    rw [hM] at h
    obtain ⟨_, rfl, h⟩ := h
    exact h
  · intro h
    apply aabbc_not_mem
    rw [hM]
    exact ⟨_, rfl, h⟩

/-- The sole-rule grammar `S → true` over `Bool`. -/
private def trueGrammar : CSGrammar Bool Unit where
  rules := [([Symbol.nonterminal ()], [Symbol.terminal true])]
  initial := ()

private theorem trueGrammar_contextSensitive : IsContextSensitive trueGrammar := by
  intro r hr
  simp only [trueGrammar, List.mem_singleton] at hr
  subst hr
  exact ⟨rfl, le_rfl⟩

private theorem true_mem : [true] ∈ language trueGrammar :=
  Cslib.Decidability.Rewriting.Derives.single
    (Cslib.Decidability.Rewriting.Step.mk (l := [Symbol.nonterminal ()])
      (r := [Symbol.terminal true]) [] [] (by simp [trueGrammar]))

/-- The grammar `S → true` has an LBA accepting the one-letter word `true`,
and every word that LBA accepts through the embedding is generated. -/
example : ∃ (Sigma : Type) (_ : DecidableEq Sigma) (_ : Finite Sigma) (emb : Bool → Sigma),
    Function.Injective emb ∧
    ∃ (Q : Type) (_ : Finite Q) (M : LinearBoundedAutomaton Q Sigma),
      M.Accepts ([true].map emb) ∧
      ∀ w : List Bool, M.Accepts (w.map emb) → w ∈ language trueGrammar := by
  obtain ⟨Sigma, hd, hf, emb, hinj, Q, hQ, M, hM⟩ :=
    csg_implies_lba trueGrammar trueGrammar_contextSensitive
  refine ⟨Sigma, hd, hf, emb, hinj, Q, hQ, M, ?_, fun w hw => ?_⟩
  · have h := true_mem
    rw [hM] at h
    obtain ⟨_, rfl, h⟩ := h
    exact h
  · rw [hM]
    exact ⟨_, rfl, hw⟩

end Cslib.CSGToLBATests
