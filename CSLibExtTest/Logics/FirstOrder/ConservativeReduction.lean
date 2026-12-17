/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ConservativeReduction

open FirstOrder CSLibExt.Logics.FirstOrder

namespace ConservativeReductionTest

private inductive Rel : ℕ → Type
  | edge : Rel 2

private def L : Language.{0, 0} := ⟨fun _ ↦ Empty, Rel⟩

/-- The contract, read back across vocabularies: for every finitely presented input signature,
a conservative reduction class carries each sentence of that signature into the class, with its
satisfiability and its finite satisfiability unchanged. The identity map is no witness here,
since the input language is not the target's; the computability of the map is read back by the
example below. -/
example (A : Language.Theory.FiniteAlphabet L) (Fragment : L.Sentence → Prop)
    (h : IsConservativeReductionClass.{0, 0} A Fragment)
    {K : Language.{0, 0}} (B : Language.Theory.FiniteAlphabet K) (φ : K.Sentence) :
    ∃ ψ, Fragment ψ ∧
      (({φ} : K.Theory).IsSatisfiable ↔ ({ψ} : L.Theory).IsSatisfiable) ∧
      (HasFiniteModel φ ↔ HasFiniteModel ψ) := by
  obtain ⟨f, _, hf, hsat, hfin⟩ := h B
  exact ⟨f φ, hf φ, hsat φ, hfin φ⟩

/-- The code map is computable and tracks the reduction on the two signatures' codings. -/
example (A : Language.Theory.FiniteAlphabet L) (Fragment : L.Sentence → Prop)
    (h : IsConservativeReductionClass.{0, 0} A Fragment)
    {K : Language.{0, 0}} (B : Language.Theory.FiniteAlphabet K) :
    ∃ (f : K.Sentence → L.Sentence) (g : ℕ → ℕ), Computable g ∧
      ∀ φ, g (B.codeSentence φ) = A.codeSentence (f φ) := by
  obtain ⟨f, ⟨g, hg, hcode⟩, _⟩ := h B
  exact ⟨f, g, hg, hcode⟩

end ConservativeReductionTest
