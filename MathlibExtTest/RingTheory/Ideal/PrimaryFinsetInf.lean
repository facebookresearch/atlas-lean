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

/-- The general theorem applies in a commutative semiring that is not a ring: the prime ideal
`(2)` of `ℕ` is `(2)`-primary, so it applies to the family constant at `(2)` over `{0, 1, 2}`. -/
example :
    ((Finset.range 3).inf fun _ ↦ Ideal.span {(2 : ℕ)}).IsPrimary ∧
      ((Finset.range 3).inf fun _ ↦ Ideal.span {(2 : ℕ)}).radical = Ideal.span {(2 : ℕ)} := by
  have hP : (Ideal.span {(2 : ℕ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).2 Nat.prime_two.prime
  exact Ideal.isPrimary_finsetInf_and_radical_finsetInf_eq_of_radical_eq ⟨0, by simp⟩
    fun _ _ ↦ ⟨hP.isPrimary, hP.radical⟩

/-- The nonemptiness hypothesis of the general theorem cannot be dropped: the empty family meets
the other hypothesis vacuously, but its intersection is the whole semiring, which is not
primary. -/
example {A ι : Type*} [CommSemiring A] (P : Ideal A) (Q : ι → Ideal A) :
    ¬ ∀ E : Finset ι, (∀ i ∈ E, (Q i).IsPrimary ∧ (Q i).radical = P) →
      (E.inf Q).IsPrimary ∧ (E.inf Q).radical = P :=
  fun h ↦ (Ideal.isPrimary_iff.1 (h ∅ (by simp)).1).1 Finset.inf_empty
