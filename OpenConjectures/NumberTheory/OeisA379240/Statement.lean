/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Defs
public import Mathlib.Data.Sum.Basic

@[expose] public section

/-!
# Primorial defects and restricted growth labels

The archived OEIS conjecture compares two first-occurrence label sequences.
The primorial logarithm and exponential use the mathematical definitions in
A376418, revision 29; they are not fitted to its finite examples. The inherited
count of divisors k^k is a different function and is replaced. The source also
reports that a published disproof used that misinterpretation; this record
makes no claim to verify that disproof or establish present-day openness.

Duplicate removal keeps first appearances, as required by lexicographic
minimality. All claimed indices are positive. The zero conventions are explicit
extensions. Credits, bibliography and literal source URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA379240

/-- Natural arithmetic derivative from the prime factorization formula. -/
def arithmeticDerivative (n : ℕ) : ℕ :=
  n.factorization.support.sum fun p => (n / p) * n.factorization p

/-- Positive integers whose prime multiplicities are smaller than the corresponding primes. -/
def HasSubprimeFactorExponents (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.factorization.support, n.factorization p < p

instance : DecidablePred HasSubprimeFactorExponents := fun n =>
  inferInstanceAs (Decidable (0 < n ∧
    ∀ p ∈ n.factorization.support, n.factorization p < p))

/-- Fully additive primorial logarithm on positive inputs; zero is extended to zero. -/
def primorialBaseLog (n : ℕ) : ℕ :=
  n.factorization.support.sum fun p => n.factorization p * primorial (p - 1)

/-- The least prime at or above the supplied threshold. -/
def leastPrimeAtLeast (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

theorem leastPrimeAtLeast_ge (n : ℕ) : n ≤ leastPrimeAtLeast n :=
  (Nat.find_spec (Nat.exists_infinite_primes n)).1

theorem leastPrimeAtLeast_prime (n : ℕ) : (leastPrimeAtLeast n).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes n)).2

/-- Mixed-radix exponential from a prime base, with quotient as the decreasing measure. -/
def primorialBaseExpFrom (n p : ℕ) (_hp : p.Prime) : ℕ :=
  if _hn : n = 0 then 1 else
    p ^ (n % p) * primorialBaseExpFrom (n / p) (leastPrimeAtLeast (p + 1))
      (leastPrimeAtLeast_prime (p + 1))
termination_by n
decreasing_by
  apply Nat.div_lt_self (Nat.pos_of_ne_zero _hn)
  have hbase : 2 ≤ p := _hp.two_le
  omega

/-- Primorial exponential, with first radix equal to two and zero mapped to one. -/
def primorialBaseExp (n : ℕ) : ℕ := primorialBaseExpFrom n 2 Nat.prime_two

/-- Exact integer primorial defect on positive inputs; zero has its chosen zero extension. -/
def primorialDefect (n : ℕ) : ℤ :=
  if n = 0 then 0 else (n : ℤ) - (primorialBaseExp (primorialBaseLog n) : ℤ)

/-- One-based restricted growth labels assigned at the first appearance of each feature. -/
def firstOccurrenceRestrictedGrowth {α : Type} [DecidableEq α] (f : ℕ → α) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    (((List.range n).map fun i => f (i + 1)).eraseDups.idxOf (f n)) + 1

/-- Disjoint individual and derivative/gcd features from the source sequence. -/
def isolatedOrDerivativeFeature (n : ℕ) : ℕ ⊕ (ℕ × ℕ) :=
  if HasSubprimeFactorExponents n then
    Sum.inr (arithmeticDerivative n, Nat.gcd (arithmeticDerivative n) n)
  else Sum.inl n

/-- Triple feature with the source-corrected primorial defect. -/
def derivativeGcdDefectFeature (n : ℕ) : ℕ × ℕ × ℤ :=
  (arithmeticDerivative n, Nat.gcd (arithmeticDerivative n) n, primorialDefect n)

/-- Karttunen's conjecture (OEIS A379240, 2024): for every n ≥ 1, the first-occurrence label of n
for isolatedOrDerivativeFeature equals its label for the triple (n′, gcd(n′, n), A376418(n)) of
derivativeGcdDefectFeature. -/
def primorial_defect_restricted_growth_equality : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    firstOccurrenceRestrictedGrowth isolatedOrDerivativeFeature n =
      firstOccurrenceRestrictedGrowth derivativeGcdDefectFeature n

end OpenConjectures.NumberTheory.OeisA379240
