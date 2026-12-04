/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.GameTheory.SlowANim
public import MathlibExt.GameTheory.SlowANimEvenParity
public import MathlibExt.GameTheory.SlowANimGeneralReduction
public import MathlibExt.GameTheory.SlowANimParity
public import MathlibExt.GameTheory.SlowANimReducedMin
public import MathlibExt.GameTheory.SlowANimReductionCap
public import MathlibExt.GameTheory.SlowANimReducedOptions
public import MathlibExt.GameTheory.SlowANimReductionOutcome
public import MathlibExt.GameTheory.SlowANimThreeStacks
public import MathlibExt.Combinatorics.SlowANimIsPPositionSetExtend
public import MathlibExt.GameTheory.SlowANimFourStacks
public import MathlibExt.GameTheory.SlowANimFiveStacks
public import MathlibExt.GameTheory.SlowANimPlayableGraph

/-!
# P-positions of Slow`A`-Nim

Statements from Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite
Families of Slow`A`-Nim*, INTEGERS 26 (2026), Article G3 (arXiv:2404.06608v3).

`SN(n, A)` is played on `n` stacks (a position is `p : Fin n → ℕ`); a move selects a nonempty
set `S` of `|S| ∈ A` nonempty stacks and removes exactly one token from each. The paper takes
`A ⊆ {1, …, n}`; every statement below carries that hypothesis. P-positions are the existing
`MetaMathlibExt.SpragueGrundy.IsP` of the game `slowANimGame n A`. The paper writes positions
in canonical (non-decreasing) form; here stacks are labelled and canonical form is imposed
only where a statement refers to it (Theorem 3).
-/

namespace MetaMathlibExt

@[expose] public section


/-- **P-positions of the reduced game of Slow $\{n-1\}$-Nim.** Let $n \ge 2$ and $A = \{n - 1\}$,
and let $\tilde P$ be a set of P-positions of the playable game graph of Slow $A$-Nim on $n$
stacks: no move of that graph joins two elements of $\tilde P$, and every reduced position
outside $\tilde P$ has a move into $\tilde P$. For a reduced position $q$, let $s$ be the
remainder of $\sum_i q_i$ modulo $2(n - 1)$ and let $o$ be the number of stacks of $q$ of odd
height. Then $s$ and $o$ have the same parity, and $q \in \tilde P$ if and only if $s < n - 2$
and $o \le s$, or $s = n - 2$ and $o \equiv n \pmod 2$, or $n - 2 < s < 2n - 3$ and
$o \le 2(n - 2) - s$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 6. -/
public theorem_wanted slowANimReduced_mem_pPositions_n_sub_one_iff (n : ℕ) (hn : 2 ≤ n)
    {P : Set {p : Fin n → ℕ // SlowANimReduced {n - 1} p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove {n - 1}) P)
    (q : {p : Fin n → ℕ // SlowANimReduced {n - 1} p}) :
    let s := (∑ i, q.1 i) % (2 * (n - 1))
    let o := (Finset.univ.filter fun i => Odd (q.1 i)).card
    s % 2 = o % 2 ∧
      (q ∈ P ↔ (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2) ∨
        (n - 2 < s ∧ s < 2 * (n - 1) - 1 ∧ o ≤ 2 * (n - 2) - s))

/-- **P-positions of the reduced game of Slow $\{n-1, n\}$-Nim.** Let $n \ge 2$ and
$A = \{n - 1, n\}$, and let $\tilde P$ be a set of P-positions of the playable game graph of
Slow $A$-Nim on $n$ stacks: no move of that graph joins two elements of $\tilde P$, and every
reduced position outside $\tilde P$ has a move into $\tilde P$. For a reduced position $q$, let
$s$ be the remainder of $\sum_i q_i$ modulo $2n - 2$ and let $o$ be the number of stacks of $q$
of odd height. Then $s$ and $o$ have the same parity, and $q \in \tilde P$ if and only if
$s < n - 2$ and $o \le s$, or $s = n - 2$, $o \equiv n \pmod 2$ and $o \ne n$, or
$n - 2 < s < 2n - 3$ and $o \le 2(n - 2) - s$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 8. -/
public theorem_wanted slowANimReduced_mem_pPositions_n_sub_one_n_iff (n : ℕ) (hn : 2 ≤ n)
    {P : Set {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove {n - 1, n}) P)
    (q : {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p}) :
    let s := (∑ i, q.1 i) % (2 * n - 2)
    let o := (Finset.univ.filter fun i => Odd (q.1 i)).card
    s % 2 = o % 2 ∧
      (q ∈ P ↔ (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2 ∧ o ≠ n) ∨
        (n - 2 < s ∧ s < 2 * n - 3 ∧ o ≤ 2 * (n - 2) - s))

end

end MetaMathlibExt
