/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sums of distinct Eisenstein primes: the rational-prime lemmas

Two classical lemmas cited in Elchin Hasanalizade,
"Sums of Distinct Eisenstein Primes", *INTEGERS* 24
(2024), Article A57
(<https://math.colgate.edu/~integers/vol24.html>), where
they are Lemmas 2 (Breusch) and 3 (Makowski) and are the
inputs to the paper's main theorem on sums of distinct
Eisenstein primes. Lemma 2 (`exists_prime_modEq_five_between`) is
proved in `MathlibExt.NumberTheory.DistinctEisensteinPrimesExistsPrimeModEqFiveBetween`.
From the journal PDF, Lemma 1, Corollary 1 and
Theorem 1 are stated too: elements `a + bω` of
`E = {a + bω : a, b ≥ 0}` are pairs `(a, b) : ℕ × ℕ`,
sums of distinct elements are sums over a `Finset`, and
"prime in `E`" is the paper's classification into the
types I-III (`IsEisensteinPrimeInE`).

Numerically checked: Lemma 2 (strict inequalities) for
`7 ≤ x ≤ 20000`, Lemma 3 for `162 ≤ n ≤ 500`, where
`161` is indeed the largest nonrepresentable integer,
and Theorem 1 for `a, b ≤ 110`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import MathlibExt.NumberTheory.DistinctEisensteinPrimes
public import MathlibExt.NumberTheory.DistinctEisensteinPrimesExistsPrimeModEqFiveBetween
public import MathlibExt.NumberTheory.DistinctEisensteinPrimeSums

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.DistinctEisensteinPrimesWanted

/-- **Lemma 1** (analogue of Kløve's lemma): let `H ⊆ E`
contain the distinct positive integers `x₁, x₂, …` with
`x_{n+1} ≤ 2 x_n`. If, for fixed `b`, every `m + bω` with
`a < m ≤ a + x₁` is a sum of distinct elements of
`H \ X`, then every `m + bω` with `m > a` is a sum of
distinct elements of `H`. The sequence is indexed from
`0` (`x 0 = x₁`).

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Lemma 1. -/
theorem_wanted sum_distinct_of_doubling_seq_real
    (H : Set (ℕ × ℕ)) (x : ℕ → ℕ) (hinj : Function.Injective x)
    (hpos : ∀ n, 0 < x n) (hdouble : ∀ n, x (n + 1) ≤ 2 * x n)
    (hxH : ∀ n, (x n, 0) ∈ H) (a b : ℕ)
    (hbase : ∀ m, a < m → m ≤ a + x 0 →
      ∃ S : Finset (ℕ × ℕ), (↑S ⊆ H \ Set.range (fun n => (x n, 0))) ∧
        ∑ z ∈ S, z = (m, b)) :
    ∀ m, a < m → ∃ S : Finset (ℕ × ℕ), ↑S ⊆ H ∧ ∑ z ∈ S, z = (m, b)

/-- **Corollary 1**: the same with the roles of the
coordinates exchanged: let `H ⊆ E` contain `y₁ω, y₂ω, …`
(the pairs `(0, y_n)`) for distinct positive integers
`y_n` with `y_{n+1} ≤ 2 y_n`, and let `Y` be the set of
these `y_nω`. If, for fixed `a`, every `a + mω` with
`b < m ≤ b + y₁` is a sum of distinct elements of
`H \ Y`, then every `a + mω` with `m > b` is a sum of
distinct elements of `H`. The sequence is indexed from
`0` (`y 0 = y₁`).

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Corollary 1. -/
theorem_wanted sum_distinct_of_doubling_seq_omega
    (H : Set (ℕ × ℕ)) (y : ℕ → ℕ) (hinj : Function.Injective y)
    (hpos : ∀ n, 0 < y n) (hdouble : ∀ n, y (n + 1) ≤ 2 * y n)
    (hyH : ∀ n, (0, y n) ∈ H) (a b : ℕ)
    (hbase : ∀ m, b < m → m ≤ b + y 0 →
      ∃ S : Finset (ℕ × ℕ), (↑S ⊆ H \ Set.range (fun n => (0, y n))) ∧
        ∑ z ∈ S, z = (a, m)) :
    ∀ m, b < m → ∃ S : Finset (ℕ × ℕ), ↑S ⊆ H ∧ ∑ z ∈ S, z = (a, m)

/-- Small cases: `2`, `5ω` and `2 + ω` (norm `3`) are
primes of `E`; `3` and `1 + ω` (a unit) are not.

Source: Elchin Hasanalizade, "Sums of Distinct
Eisenstein Primes", INTEGERS 24 (2024), Article A57,
Sections 2 and 3. -/
theorem isEisensteinPrimeInE_small :
    IsEisensteinPrimeInE (2, 0) ∧ IsEisensteinPrimeInE (0, 5) ∧
      IsEisensteinPrimeInE (2, 1) ∧ ¬ IsEisensteinPrimeInE (3, 0) ∧
      ¬ IsEisensteinPrimeInE (1, 1) := by
  decide

end MathlibExt.NumberTheory.DistinctEisensteinPrimesWanted
