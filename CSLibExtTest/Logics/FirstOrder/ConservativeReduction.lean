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

/-- The class of all sentences is a conservative reduction class of itself, by the identity map,
whose code map is the identity on ℕ. -/
example (A : Language.Theory.FiniteAlphabet L) :
    IsConservativeReductionClass A (fun _ => True) :=
  ⟨id, ⟨id, Computable.id, fun _ => rfl⟩, fun _ => trivial, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- A conservative reduction class carries each sentence into the class with its satisfiability
unchanged. -/
example (A : Language.Theory.FiniteAlphabet L) (Fragment : L.Sentence → Prop)
    (h : IsConservativeReductionClass A Fragment) (φ : L.Sentence) :
    ∃ ψ, Fragment ψ ∧
      (({φ} : L.Theory).IsSatisfiable ↔ ({ψ} : L.Theory).IsSatisfiable) := by
  obtain ⟨f, _, hf, hsat, _⟩ := h
  exact ⟨f φ, hf φ, hsat φ⟩

end ConservativeReductionTest
