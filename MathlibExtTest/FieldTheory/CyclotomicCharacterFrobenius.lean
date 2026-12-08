/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.CyclotomicCharacterFrobenius
import MathlibExt.RingTheory.Valuation.FrobeniusExists
import MathlibExt.RingTheory.Valuation.FrobeniusRootsOfUnity

#check @Field.ellAdicCyclotomicCharacter_eq_one_of_mem_inertiaSubgroupIn
#check @Field.ellAdicCyclotomicCharacter_eq_of_isFrobeniusAt

-- Over `ℚ`, at a valuation subring of `ℚ̄` lying over a prime `p ≠ ℓ`: `χ_ℓ` is trivial on
-- inertia, and `χ_ℓ(σ) = p` for a Frobenius `σ` at `p`.
example (p ℓ : ℕ) [Fact ℓ.Prime] (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    (σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ p)
    (hτ : τ ∈ A.inertiaSubgroupIn ℚ) :
    (Field.ellAdicCyclotomicCharacter ℚ ℓ σ : ℤ_[ℓ]) = p ∧
      Field.ellAdicCyclotomicCharacter ℚ ℓ τ = 1 := by
  have hℓ : ¬ A.LiesOverPrime ℓ := fun h => hpℓ (hA.eq_of_liesOverPrime hp Fact.out h)
  exact ⟨Field.ellAdicCyclotomicCharacter_eq_of_isFrobeniusAt ℓ hℓ hσ,
    Field.ellAdicCyclotomicCharacter_eq_one_of_mem_inertiaSubgroupIn ℓ hℓ hτ⟩

-- With the Frobenius elements of `ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime`: every
-- valuation subring of `ℚ̄` over a prime `p ≠ ℓ` has an element of `G_ℚ` with `χ_ℓ = p`.
example (p ℓ : ℕ) [Fact ℓ.Prime] (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (Field.ellAdicCyclotomicCharacter ℚ ℓ σ : ℤ_[ℓ]) = p := by
  obtain ⟨σ, hσ⟩ := ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime hp A hA
  exact ⟨σ, Field.ellAdicCyclotomicCharacter_eq_of_isFrobeniusAt ℓ
    (fun h => hpℓ (hA.eq_of_liesOverPrime hp Fact.out h)) hσ⟩
