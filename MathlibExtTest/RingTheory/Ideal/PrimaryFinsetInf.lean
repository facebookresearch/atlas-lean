/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Ideal.PrimaryFinsetInf
import Mathlib.Data.Nat.Prime.Int

/-- Two `P`-primary ideals: their intersection is primary with radical `P`. -/
example {A : Type*} [CommRing A] {P Q₁ Q₂ : Ideal A} (hP : P.IsPrime)
    (h₁ : Q₁.IsPrimary ∧ Q₁.radical = P) (h₂ : Q₂.IsPrimary ∧ Q₂.radical = P) :
    (Q₁ ⊓ Q₂).IsPrimary ∧ (Q₁ ⊓ Q₂).radical = P := by
  simpa using Ideal.isPrimary_finsetInf_and_radical_finsetInf_eq hP
    (E := ({0, 1} : Finset ℕ)) (Q := fun i ↦ if i = 0 then Q₁ else Q₂) ⟨0, by simp⟩
    (by simp [h₁, h₂])

/-- The hypotheses hold in a concrete ring: the prime ideal `(2)` of `ℤ` is `(2)`-primary, so the
theorem applies to the family constant at `(2)` over `{0, 1, 2}`. -/
example :
    ((Finset.range 3).inf fun _ ↦ Ideal.span {(2 : ℤ)}).IsPrimary ∧
      ((Finset.range 3).inf fun _ ↦ Ideal.span {(2 : ℤ)}).radical = Ideal.span {(2 : ℤ)} := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two
  exact Ideal.isPrimary_finsetInf_and_radical_finsetInf_eq hP ⟨0, by simp⟩
    fun _ _ ↦ ⟨hP.isPrimary, hP.radical⟩

/-- The nonemptiness hypothesis cannot be dropped: the empty intersection is the whole ring,
which is not primary. -/
example {A ι : Type*} [CommRing A] (Q : ι → Ideal A) : ¬ ((∅ : Finset ι).inf Q).IsPrimary :=
  fun h ↦ (Ideal.isPrimary_iff.1 h).1 Finset.inf_empty
