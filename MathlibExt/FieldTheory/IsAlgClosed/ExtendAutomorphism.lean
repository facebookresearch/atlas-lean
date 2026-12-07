/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Automorphisms of a subfield of an algebraically closed field extend

Let `Ω` be an algebraically closed field and `A` a subfield of `Ω`. Every ring automorphism
`σ` of `A` is the restriction of a ring automorphism of `Ω`
(`IsAlgClosed.exists_ringEquiv_restrict_eq`). In particular every field automorphism of the
algebraic closure `ℚ̄` of `ℚ` in `ℂ` is the restriction of a field automorphism of `ℂ`, which then
fixes pointwise every subfield of `ℚ̄` that `σ` fixes (`Complex.exists_ringEquiv_restrict_eq`).

## Proof

Let `T` be a transcendence basis of `Ω` over `A` (`exists_isTranscendenceBasis`). As `T` is
algebraically independent over `A`, the subring `A[T]` is a polynomial ring over `A`
(`AlgebraicIndependent.aevalEquiv`), so `σ` extends to an automorphism of `A[T]` fixing `T`,
by applying `σ` to the coefficients (`MvPolynomial.mapEquiv`). The field `Ω` is an algebraic
closure of `A[T]` (`IsAlgClosed.isAlgClosure_of_transcendence_basis`), so that automorphism
extends to an automorphism of `Ω` (`IsAlgClosure.equivOfEquiv`).
-/

@[expose] public section

namespace IsAlgClosed

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

/-- **Automorphisms of a subfield of an algebraically closed field extend.** Let `Ω` be an
algebraically closed field and `A` a subfield of `Ω`. Every ring automorphism `σ` of `A` is the
restriction of a ring automorphism `τ` of `Ω`: `τ x = σ x` for every `x ∈ A`.

Milne uses a related extension between two possibly different subfields of `ℂ`; this theorem
proves the case of an automorphism of one subfield. The proof, through a transcendence basis of
`Ω` over `A`, is standard and is written out in the module documentation. -/
theorem exists_ringEquiv_restrict_eq (A : Subfield Ω) (σ : A ≃+* A) :
    ∃ τ : Ω ≃+* Ω, ∀ x : A, τ x = σ x := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A Ω
  set v : t → Ω := Subtype.val
  let S := Algebra.adjoin A (Set.range v)
  have : IsAlgClosure S Ω := isAlgClosure_of_transcendence_basis v ht
  let e : S ≃+* S := ht.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv t σ).trans ht.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun x => ?_⟩
  have hx : ((x : Ω)) = algebraMap S Ω (algebraMap A S x) := rfl
  have he : e (algebraMap A S x) = algebraMap A S (σ x) := by
    have hmap : MvPolynomial.mapEquiv t σ (algebraMap A (MvPolynomial t A) x) =
        algebraMap A (MvPolynomial t A) (σ x) := by
      simp [MvPolynomial.mapEquiv_apply, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, hmap]
    rfl
  rw [hx, IsAlgClosure.equivOfEquiv_algebraMap, he]
  rfl

end IsAlgClosed

namespace Complex

/-- **Automorphisms of `ℚ̄` extend to `ℂ`.** Let `ℚ̄ = algebraicClosure ℚ ℂ` be the algebraic
closure of `ℚ` in `ℂ`. Every field automorphism `σ` of `ℚ̄` is the restriction of a field
automorphism `τ` of `ℂ`: `τ x = σ x` for every `x ∈ ℚ̄`. Consequently, if `σ` fixes every element
of a subset `K` of `ℚ̄` (for instance a subfield), so does `τ`.

This is `IsAlgClosed.exists_ringEquiv_restrict_eq` for the subfield `ℚ̄` of `ℂ`.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Chapter 12,
proof of Theorem 12.8, p. 124, which uses a related extension between two possibly different
subfields of `ℂ` ("there is an isomorphism $\mathbb{Q}[z] \to \mathbb{Q}[z']$ which can be
extended to an automorphism of $\mathbb{C}$"); this theorem is the case of an automorphism of
the one subfield `ℚ̄`, and its proof is standard. -/
theorem exists_ringEquiv_restrict_eq (σ : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ) :
    ∃ τ : ℂ ≃+* ℂ, (∀ x : algebraicClosure ℚ ℂ, τ x = σ x) ∧
      ∀ K : Set (algebraicClosure ℚ ℂ), (∀ x ∈ K, σ x = x) → ∀ x ∈ K, τ x = x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_ringEquiv_restrict_eq (algebraicClosure ℚ ℂ).toSubfield σ
  refine ⟨τ, hτ, fun K hK x hx => ?_⟩
  rw [hτ x, hK x hx]

end Complex
