/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Combinatorial identities for the bi-periodic Fibonacci numbers squared

Statements from Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the
Bi-Periodic Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article
belaggoun01132024.

The bi-periodic Fibonacci numbers squared `q²_n` are defined by the paper's third-order
recurrence (1.1) (`biPeriodicFibonacciSq`). The weighted tilings of Section 2 are modelled on the
`2n` half-cells `0, …, 2n - 1` of an `n`-board, half-cell `h` lying in cell `⌊h/2⌋ + 1`: a
`(1/2, 1/2)`-fence at position `k` has its posts on half-cells `k` and `k + 2` (gap `k + 1`), a
tiling is a set `F` of fence positions with pairwise disjoint posts, and every half-cell not
covered by a post holds a half-square, of weight `a` in an odd cell and `b` in an even cell. Two
fences at positions `k`, `k + 1` interlock into a bifence; it is a free bifence (a metatile of its
own, covering two whole cells) exactly when `k` is even.

The statements with `a = b = 1` use `Nat.fib`; `ξ(n) = n % 2`.

Proved in `MathlibExt.Combinatorics.Enumerative.FibonacciSquaredAddition`, which this module
imports: `fib_add_sq_eq` and `two_mul_sum_fib_sq`. The weighted sum `fib_succ_sq_sub_parity_eq_sum`
is proved in `MathlibExt.Combinatorics.Enumerative.FibonacciSquaredWeightedSum`.
-/
module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.FenceTilingSum
public import MathlibExt.Combinatorics.Enumerative.FibonacciSquaredAddition
public import MathlibExt.Combinatorics.Enumerative.FibonacciSquaredBinomialSum
public import MathlibExt.Combinatorics.Enumerative.FibonacciSquaredWeightedSum
public import MathlibExt.Combinatorics.Enumerative.NoFreeBifenceTilingRecurrence

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- **Weighted fence tilings of the empty board.** For elements $a$ and $b$ of a commutative
semiring $R$, the weighted number $S_0$ of tilings of the $0$-board by half-squares and
$(1/2, 1/2)$-fences equals $1$: the only tiling is the empty one.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
proof of Lemma 2.1. -/
@[simp]
theorem fenceTilingSum_zero {R : Type*} [CommSemiring R] (a b : R) : fenceTilingSum a b 0 = 1 := by
  simp [fenceTilingSum, fenceTilings, fenceTilingWeight, filter_singleton]

/-- **Weighted fence tilings of the one-cell board.** For elements $a$ and $b$ of a commutative
semiring $R$, the weighted number $S_1$ of tilings of a $1$-board by half-squares and
$(1/2, 1/2)$-fences, a half-square weighing $a$ in an odd cell and $b$ in an even cell, equals
$a^2$: the only tiling has two half-squares in cell $1$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
proof of Theorem 2.2. -/
@[simp]
theorem fenceTilingSum_one {R : Type*} [CommSemiring R] (a b : R) :
    fenceTilingSum a b 1 = a ^ 2 := by
  simp [fenceTilingSum, fenceTilings, fenceTilingWeight, filter_singleton, prod_range_succ, sq]

/-- **Weighted count of bifence-free fence tilings.** Let $a$, $b$ be elements of a commutative
semiring and $n \ge 0$. Two fences at positions $k$ and $k + 1$ form a bifence. The weighted number
$C_n$ of tilings with no bifence is the sum of the weights, with half-square weights $a$ and $b$,
of the fence tilings $F$ of the $n$-board with no bifence, that is, with $k + 1 \notin F$ for every
$k \in F$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.15. -/
def noBifenceTilingSum {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) : R :=
  ∑ F ∈ (fenceTilings n).filter (fun F => ∀ k ∈ F, k + 1 ∉ F), fenceTilingWeight a b n F

/-- **Tilings of the empty board with no bifence.** For all elements $a$, $b$ of a commutative
semiring, the weighted number $C_0$ of tilings of the $0$-board with no bifence, with half-square
weights $a$ and $b$, equals $1$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.15. -/
@[simp]
theorem noBifenceTilingSum_zero {R : Type*} [CommSemiring R] (a b : R) :
    noBifenceTilingSum a b 0 = 1 := by
  simp [noBifenceTilingSum, fenceTilings, fenceTilingWeight, filter_singleton]





/-- **Closed formula for bifence-free fence tilings.** Let $a$, $b$ be nonzero elements of a field
and let $\xi(n) = n \bmod 2$. For every natural number $n$, the weighted number $C_n$ of tilings of
the $n$-board by half-squares and $(1/2, 1/2)$-fences with no bifence, with half-square weights
$a$ and $b$, is
$$
C_n = \left(\frac{a}{b}\right)^{\xi(n)}
\sum_{i=0}^{\lfloor 2n/3 \rfloor} \binom{2n-2i}{i} (ab)^{n-i}.
$$

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.15 (`fq-2024-belaggoun01132024-lem-3.15`). -/
public theorem_wanted noBifenceTilingSum_eq_sum_choose {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    noBifenceTilingSum a b n =
      (a / b) ^ (n % 2) *
        ∑ i ∈ range (2 * n / 3 + 1), ((2 * n - 2 * i).choose i : K) * (a * b) ^ (n - i)

end

end MetaMathlibExt
