/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Unique minimal primes descend along flat local homomorphisms

* `existsUnique_mem_minimalPrimes_of_flat_of_isLocalHom`: if `A → B` is a flat local homomorphism
  of local rings and `B` has a unique minimal prime ideal, then so does `A`.

A flat local homomorphism is faithfully flat (`Module.FaithfullyFlat.of_flat_of_isLocalHom`), hence
surjective on spectra (`PrimeSpectrum.comap_surjective_of_faithfullyFlat`); every minimal prime of
`A` is then the contraction of the minimal prime of `B`.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.4 (Tag 047M), the step from the base
change to the original local ring.
-/

@[expose] public section

/-- **Unique minimal primes descend along flat local homomorphisms.** Let `A → B` be a local
homomorphism of local rings with `B` flat over `A`. If `B` has a unique minimal prime ideal, then
so does `A`: every minimal prime of `A` is the contraction of the minimal prime of `B`. This is the
step "the result for `𝒪_{G_K, g'}` implies the result for `𝒪_{G, g}`" in the proof of the Stacks
project, Groupoid Schemes, Lemma 39.7.4 (Tag 047M). -/
theorem existsUnique_mem_minimalPrimes_of_flat_of_isLocalHom {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] (h : ∃! q : Ideal B, q ∈ minimalPrimes B) :
    ∃! p : Ideal A, p ∈ minimalPrimes A := by
  obtain ⟨q, hq, hq'⟩ := h
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hmin : ∀ p ∈ minimalPrimes A, p = q.comap (algebraMap A B) := by
    intro p hp
    have hpp : p.IsPrime := hp.1.1
    obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B)
      ⟨p, hpp⟩
    have hQp : Q.asIdeal.comap (algebraMap A B) = p := congrArg PrimeSpectrum.asIdeal hQ
    obtain ⟨q', hq'min, hq'le⟩ := Ideal.exists_minimalPrimes_le (J := Q.asIdeal) bot_le
    obtain rfl : q' = q := hq' q' hq'min
    have hle : q'.comap (algebraMap A B) ≤ p := hQp ▸ Ideal.comap_mono hq'le
    have : q'.IsPrime := hq'min.1.1
    have hprime : (q'.comap (algebraMap A B)).IsPrime := Ideal.comap_isPrime _ _
    exact (hp.2 ⟨hprime, bot_le⟩ hle).antisymm hle
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (R := A) (I := ⊥) (by simp)
  exact ⟨p, hp, fun p' hp' => (hmin p' hp').trans (hmin p hp).symm⟩
