/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.Combinatorics.Enumerative.TotienomialCoefficient
public import MathlibExt.NumberTheory.BinomidAverage
public import MathlibExt.NumberTheory.BinomidPartialSum
public import MathlibExt.NumberTheory.BinomidPrimeDivisibility
public import MathlibExt.NumberTheory.GeneralizedFibocatalanNumber
public import MathlibExt.NumberTheory.PrimeDvdChoose
public import MathlibExt.NumberTheory.BinomidIndexAdd
public import MathlibExt.NumberTheory.BinomidIndexBinomidUpperAverageEqISup
public import MathlibExt.NumberTheory.BinomidIndexApplyPeriodEqApplyZero
public import MathlibExt.NumberTheory.BinomidIndexPeriodicOfMonotone
public import MathlibExt.NumberTheory.BinomidIndexBinomidShiftImageInterEqZero

namespace MetaMathlibExt

@[expose] public section


/-- **Primes divide all inner Fibonomial coefficients of infinitely many rows.** Let $F_n$ be
the Fibonacci numbers and $F_n! = F_1 F_2 \cdots F_n$ the Fibonacci factorial. For every prime
$p$ there are infinitely many natural numbers $n$ such that for every $k$ with $1 \le k < n$ the
Fibonomial coefficient $F_n! / (F_k! \, F_{n-k}!)$ is an integer multiple of $p$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Corollary 4
(`integers-2024-A53-cor-4`). -/
public theorem_wanted infinite_setOf_prime_dvd_fibonomial {p : ℕ} (hp : p.Prime) :
    {n : ℕ | ∀ k, 1 ≤ k → k < n → ∃ z : ℤ,
      fibonacciFactorial n / (fibonacciFactorial k * fibonacciFactorial (n - k))
        = (p : ℚ) * z}.Infinite

/-- **Lex-minimal extensions satisfy the Average Condition.** Every lex-minimal extension
satisfies the Average Condition.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Lemma 3
(`integers-2024-A53-lem-3`). -/
public theorem_wanted IsLexMinimalExtension.binomidAverageCondition {η : ℕ → ℕ}
    (hη : IsLexMinimalExtension η) : BinomidAverageCondition η

/-- **The Average Condition gives eventually periodic lex-minimal extensions.** If an
infinite binomid index $e = (e_1, e_2, \dots)$ satisfies the Average Condition, then $e$ is
a lex-minimal extension, that is, the lex-minimal extension of $(e_1, \dots, e_m)$ for some
$m \ge 0$, and $e$ is eventually periodic: there are $N$ and $p \ge 1$ such that
$e_{n+p} = e_n$ for all $n \ge N$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Theorem 1
(`integers-2024-A53-thm-1`). -/
public theorem_wanted IsBinomidIndex.isLexMinimalExtension_and_eventually_periodic
    {η : ℕ → ℕ} (hη : IsBinomidIndex η) (hac : BinomidAverageCondition η) :
    IsLexMinimalExtension η ∧ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → η (n + p) = η n

end

end MetaMathlibExt
