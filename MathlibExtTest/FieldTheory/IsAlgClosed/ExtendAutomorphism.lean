/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.IsAlgClosed.ExtendAutomorphism

#check @IsAlgClosed.exists_ringEquiv_restrict_eq
#check @Complex.exists_ringEquiv_restrict_eq

/-- The extension of an automorphism of `ℚ̄` agrees with it at every point of `ℚ̄`. -/
example (σ : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ) (x : algebraicClosure ℚ ℂ) :
    ∃ τ : ℂ ≃+* ℂ, τ x = σ x := by
  obtain ⟨τ, hτ, -⟩ := Complex.exists_ringEquiv_restrict_eq σ
  exact ⟨τ, hτ x⟩

/-- The identity of a subfield of `ℂ` extends, and the extension fixes the subfield. -/
example (A : Subfield ℂ) : ∃ τ : ℂ ≃+* ℂ, ∀ x : A, τ x = x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_ringEquiv_restrict_eq A (RingEquiv.refl A)
  exact ⟨τ, fun x => by simpa using hτ x⟩

/-- Every automorphism `σ` of `ℚ̄` fixing a set `K` pointwise extends to an automorphism of `ℂ`
that both agrees with `σ` on `ℚ̄` and fixes `K`. -/
example (σ : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ) (K : Set (algebraicClosure ℚ ℂ))
    (hK : ∀ x ∈ K, σ x = x) :
    ∃ τ : ℂ ≃+* ℂ, (∀ x : algebraicClosure ℚ ℂ, τ x = σ x) ∧ ∀ x ∈ K, τ x = x := by
  obtain ⟨τ, hτσ, hτ⟩ := Complex.exists_ringEquiv_restrict_eq σ
  exact ⟨τ, hτσ, hτ K hK⟩
