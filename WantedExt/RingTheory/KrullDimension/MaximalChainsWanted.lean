/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Maximal chains of primes in finitely generated domains (wanted)

In a finitely generated algebra over a field that is a domain, every maximal chain of prime
ideals has length the Krull dimension. A chain of primes is an `LTSeries` of points of the prime
spectrum, and it is maximal when no prime ideal can be added to it to form a longer chain.
-/

@[expose] public section

namespace WantedExt.RingTheory.KrullDimension

/-- **Maximal chains of primes in a finitely generated domain have length the dimension.**
Let `K` be a field and `R` a finitely generated `K`-algebra that is a domain. Let
`s : LTSeries (PrimeSpectrum R)` be a chain `p₀ ⊊ ⋯ ⊊ pₘ` of prime ideals of `R` that is maximal,
that is, no prime ideal can be added to it to form a longer chain: whenever a chain `t` has as
its primes those of `s` together with one prime `q`, the chain `t` is not longer than `s`. Then
the length `m` of `s` equals `ringKrullDim R`, the Krull dimension of `R`.

Source: Altman and Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013,
Section 15. Lemma (15.9), p. 91, shows that in this setting a chain of primes has length at most
the transcendence degree over `K` of the fraction field of `R`, with equality exactly for the
chains that are not a proper subchain of a longer chain; Theorem (15.13), p. 92, identifies that
transcendence degree with the dimension of `R`. -/
theorem_wanted maximal_chain_length_eq_ringKrullDim (K R : Type*) [Field K] [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] (s : LTSeries (PrimeSpectrum R))
    (hs : ∀ (q : PrimeSpectrum R) (t : LTSeries (PrimeSpectrum R)),
      Set.range t = insert q (Set.range s) → t.length ≤ s.length) :
    (s.length : WithBot ℕ∞) = ringKrullDim R

end WantedExt.RingTheory.KrullDimension
