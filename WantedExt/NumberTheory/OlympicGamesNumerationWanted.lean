/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Rayleigh
public import MathlibExt.NumberTheory.BronzeMetallicIdentities
public import MathlibExt.NumberTheory.GreedyOddFibonacciFloor
public import MathlibExt.NumberTheory.OlympicGamesNumerationFloorGreedyPellHalfCompanion
public import MathlibExt.NumberTheory.OddFibonacciGoldenRatio
public import MathlibExt.NumberTheory.OddFibonacciRepresentation
public import MathlibExt.NumberTheory.PellLucasSequence
public import MathlibExt.NumberTheory.PellNumberSequence
public import MathlibExt.NumberTheory.PellSilverRatio
public import MathlibExt.NumberTheory.OlympicGamesNumerationExistsPellHalfCompanionRepresentation
public import MathlibExt.NumberTheory.OlympicGamesNumerationExistsTwoPellHalfCompanionRepresentation
public import MathlibExt.NumberTheory.OlympicGamesNumerationFloorGreedyMixedBronze
public import MathlibExt.NumberTheory.OlympicGamesNumerationFloorGreedyBronzeCompanionSumMul
public import MathlibExt.NumberTheory.OlympicGamesNumerationFloorGreedyTwoPell
public import MathlibExt.NumberTheory.OlympicGamesBronzePositions

/-!
# Fibonacci and Pell numeration identities from the Olympic games

Statements from Michael Fisher, Keith Hazen, and Craig Tennenhouse, *Olympic Games: Three
Impartial Games with Infinite Octal Codes*, INTEGERS 24 (2024), Article G3.

The paper's Fibonacci numbers `F_n` are `Nat.fib n`, its Pell numbers `P_n` are `pellNumber n`
(`0, 1, 2, 5, 12, …`), and its half-companion Pell numbers `H_n` are `pellLucasSequence n`
(`1, 1, 3, 7, 17, …`, OEIS A001333). The constant `α = 1 + √2` is fixed in Section 4 of the
paper.

The bronze numbers `B_n` (`0, 1, 3, 10, 33, …`, `B_{n+1} = 3B_n + B_{n-1}`) are
`lucasU bronzeLucasParams n`; the companion bronze numbers of the first and second type are
`C_n = B_{n+1} - 2B_n` (`1, 1, 4, 13, 43, …`) and `D_n = B_{n+1} - B_n` (`1, 2, 7, 23, 76, …`),
i.e. the paper's `C_n = B_n + B_{n-1}` and `D_n = 2B_n + B_{n-1}` with `B_{-1} = 1`.

The floor identities (Theorems 2, 6, 10) concern the representations of Theorems 1, 4, 5, 8, 9
built greedily in their proofs ("choose the largest …"). The greedy digit sequence is
characterized by partial sums: for every `m`, the part of the sum below the `m`-th term is less
than the `m`-th term. The printed digit conditions do not single it out, and the identities fail
for other digit sequences satisfying them (e.g. `26 = F_7 + 2F_5 + F_3 + F_1` satisfies the
conditions of Theorem 1 with nonzero top digit, but `⌊26φ⌋ = 42 ≠ 41 = F_8 + 2F_6 + F_4 + F_2`).
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **P-positions of the gold game.** Let $\varphi$ be the golden ratio and $F_n$ the Fibonacci
numbers ($F_1 = F_2 = 1$). In the gold game a heap of $n$ tokens may be removed entirely when
$n = \lfloor k\varphi \rfloor$ for some integer $k \ge 1$, and $i$ tokens may be removed from a
heap of $n > i$ tokens, leaving $n - i$, when $i = \lfloor k(1 + \varphi) \rfloor$ for some
integer $k \ge 1$ (the Beatty octal moves for $\varphi$ and $1 + \varphi$). Let $S$ be the set of
natural numbers consisting of $0$ and the $F_{2k+1}$ for $k \ge 1$, that is $0, 2, 5, 13, 34, \dots$
Then $S$ is stable: no move leads from a heap size in $S$ to a heap size in $S$. And $S$ is
absorbing: from every heap size outside $S$ some move leads to a heap size in $S$.

Since every move shrinks the heap, a stable and absorbing set is the set of P-positions, so the
P-positions of the gold game are exactly the heap sizes in $S$.

Source: Michael Fisher, Keith Hazen, and Craig Tennenhouse, *Olympic Games: Three Impartial
Games with Infinite Octal Codes*, INTEGERS 24 (2024), Article G3, Theorem 3. -/
theorem_wanted goldGame_pPositions (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔ x = 0 ∨ ∃ k, 1 ≤ k ∧ x = Nat.fib (2 * k + 1)) :
    (∀ x y, x ∈ P → beattyOctalMove Real.goldenRatio (1 + Real.goldenRatio) x y → y ∉ P) ∧
      ∀ x, x ∉ P → ∃ y, beattyOctalMove Real.goldenRatio (1 + Real.goldenRatio) x y ∧ y ∈ P

/-- **P-positions of the silver game.** Let $P_n$ be the Pell numbers and $H_n$ the Pell–Lucas
numbers ($H_0 = H_1 = 1$, $H_{n+2} = 2H_{n+1} + H_n$). In the silver game a heap of $n$ tokens
may be removed entirely when $n = \lfloor k(1 + \sqrt 2) \rfloor$ for some integer $k \ge 1$, and
$i$ tokens may be removed from a heap of $n > i$ tokens, leaving $n - i$, when
$i = \lfloor k(2 + \sqrt 2)/2 \rfloor$ for some integer $k \ge 1$ (the Beatty octal moves for
$1 + \sqrt 2$ and $(2 + \sqrt 2)/2$). Let $S$ be the set of natural numbers consisting of $0$ and
the $P_{2k+1}$ and $H_{2k+2}$ for $k \ge 0$, that is $0, 1, 3, 5, 17, 29, 99, \dots$ Then $S$ is
stable: no move leads from a heap size in $S$ to a heap size in $S$. And $S$ is absorbing: from
every heap size outside $S$ some move leads to a heap size in $S$.

Since every move shrinks the heap, a stable and absorbing set is the set of P-positions, so the
P-positions of the silver game are exactly the heap sizes in $S$.

Source: Michael Fisher, Keith Hazen, and Craig Tennenhouse, *Olympic Games: Three Impartial
Games with Infinite Octal Codes*, INTEGERS 24 (2024), Article G3, Theorem 7. -/
theorem_wanted silverGame_pPositions (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔
      x = 0 ∨ ∃ k, x = pellNumber (2 * k + 1) ∨ x = pellLucasSequence (2 * k + 2)) :
    (∀ x y, x ∈ P → beattyOctalMove (1 + Real.sqrt 2) ((2 + Real.sqrt 2) / 2) x y → y ∉ P) ∧
      ∀ x, x ∉ P → ∃ y, beattyOctalMove (1 + Real.sqrt 2) ((2 + Real.sqrt 2) / 2) x y ∧ y ∈ P

end

end MetaMathlibExt
