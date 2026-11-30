/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Ideal.MinimalPrimeFlat

/-!
# Tests for unique minimal primes along flat local homomorphisms
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Ideal.MinimalPrimeFlat

/-- A local ring with a flat local homomorphism into a local domain has a unique minimal prime. -/
example {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] [IsDomain B] :
    ∃! p : Ideal A, p ∈ minimalPrimes A := by
  refine existsUnique_mem_minimalPrimes_of_flat_of_isLocalHom (B := B) ⟨⊥, ?_, fun q hq => ?_⟩
  · rw [IsDomain.minimalPrimes_eq_singleton_bot]
    rfl
  · rwa [IsDomain.minimalPrimes_eq_singleton_bot] at hq

end MathlibExtTest.RingTheory.Ideal.MinimalPrimeFlat
