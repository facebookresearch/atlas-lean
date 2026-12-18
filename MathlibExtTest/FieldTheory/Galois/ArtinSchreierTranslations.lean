/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Galois.ArtinSchreierTranslations

open IntermediateField

/-- An Artin–Schreier extension is Galois. -/
example {K E : Type*} [Field K] [Field E] [Algebra K E] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) {α : E} (hα : α ^ p - α - algebraMap K E a = 0) : IsGalois K K⟮α⟯ :=
  (Polynomial.artinSchreier_isGalois_and_translations p a hα).1

/-- Its Galois group has order dividing `p`. -/
example {K E : Type*} [Field K] [Field E] [Algebra K E] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) {α : E} (hα : α ^ p - α - algebraMap K E a = 0) :
    Nat.card (K⟮α⟯ ≃ₐ[K] K⟮α⟯) ∣ p := by
  obtain ⟨-, f, -, -, -, h⟩ := Polynomial.artinSchreier_isGalois_and_translations p a hα
  exact h
