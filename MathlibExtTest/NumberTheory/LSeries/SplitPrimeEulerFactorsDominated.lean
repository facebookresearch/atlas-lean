/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.SplitPrimeEulerFactorsDominated

/-!
# Domination of the Euler factors at split primes: API checks

The empty set of primes, and the conjuncts for a general set of split primes.
-/

@[expose] public section

open MetaMathlibExt MetaMathlibExt.AbsMoebiusKronecker MetaMathlibExt.SplitPrimeEulerFactors

/-- For the empty set of primes the product, and so the L-series of `g_∅`, is `1`. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (splitCoeff ∅ n : ℂ)) s = 1 := by
  rw [(splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym hD (S := ∅) (by simp)).1 s hs,
    Finset.prod_empty]

/-- The domination for any set of split primes. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ kroneckerSym D p = 1) (n : ℕ) :
    |splitCoeff S n| ≤ nu D n :=
  (splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym hD hS).2 n

#check @splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym
