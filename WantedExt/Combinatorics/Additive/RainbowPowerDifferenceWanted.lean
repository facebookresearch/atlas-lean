/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceComponents
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceNegation
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifference
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceCycles
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceShift
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceRainbowFreePowDiffIff
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceNotBothAPropertyOfCoprime
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceExistsRainbowPowDiffOfCoprimePairs
public import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceExistsCardColorClassLeDivMinFacOfRainbowFreePowDiff

/-! # Rainbow-free colorings for `x - y = z ^ k`

Statement-only requests from Ansaldi, Cowley, Green, Kim and Rapp. A coloring `c` is
rainbow-free for `x - y = z ^ k` when no solution has `c x`, `c y`, `c z` pairwise distinct,
and exact when every color is used (`Function.Surjective c`). The digraph `G^k_p` has vertex
set `ZMod p` and edges `a → a ^ k`; two vertices lie in the same (weak) component exactly when
`a ^ k ^ m = b ^ k ^ n` for some `m n : ℕ`. Color-class sizes are `Nat.card`s of subtypes.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Upper density threshold for rainbow solutions of $x - y = z^k$.** Let $k \ge 2$ be an
integer, $s = \lfloor k/2\rfloor$ and $\delta = (4^s-1)/(3\cdot 4^s)$. Color the positive integers
with three colors. Suppose there is an $\varepsilon>0$ such that for arbitrarily large $N$,
**every** color occurs more than $(\delta+\varepsilon)N$ times in the same prefix
$\{1,\ldots,N\}$. Then some positive $x,y,z$ satisfy $x=y+z^k$ and have pairwise distinct colors.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings
and Rainbow Numbers for $x-y=z^k$*, INTEGERS 24 (2024), A105, [Lemma 6, pp. 8–9, and the proof of
Theorem 3, p. 9](https://math.colgate.edu/~integers/y105/y105.pdf#page=8). The hypothesis here is the common-prefix proportion
form: it implies, but is not identical to, the count condition printed in Lemma 6.

Source claims: Lemma 6 uses the minimum of three counts on one prefix. The printed statement of
Theorem 3 (p. 9) instead uses the separate upper density of each color class. That version is
false as stated; see
`MetaMathlibExt.RainbowPowerDifferenceCounterexample.not_exists_rainbow_powDiff_of_upperDensity`. -/
public theorem_wanted exists_rainbow_powDiff_of_upperDensity (k : ℕ) (hk : 2 ≤ k)
    (c : ℕ → Fin 3)
    (hdens : ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ ∀ i : Fin 3,
      ((4 : ℝ) ^ (k / 2) - 1) / (3 * 4 ^ (k / 2)) + ε <
        (((Finset.Icc 1 N).filter fun x => c x = i).card : ℝ) / N) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y + z ^ k ∧
      c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z

/-- **Rainbow number of the power-difference equation modulo a prime, even exponent.** Let $p$ be
a prime and $k$ an even natural number. A coloring of $\mathbb{Z}/p\mathbb{Z}$ with $r$ colors is
exact if it uses every color, and a solution of $x - y = z^k$ in $\mathbb{Z}/p\mathbb{Z}$ is
rainbow if $x$, $y$ and $z$ receive pairwise distinct colors. Then the least $r \ge 3$ such that
every exact coloring of $\mathbb{Z}/p\mathbb{Z}$ with $r$ colors has a rainbow solution of
$x - y = z^k$ is $3$ if every prime factor of $p - 1$ divides $k$, and $4$ otherwise.

The bound $r \ge 3$ is part of the definition: a rainbow solution needs three colors, and for
$r = 0$ the condition would hold vacuously, as $\mathbb{Z}/p\mathbb{Z}$ has no coloring with no
colors.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 7
(`integers-2024-A105-thm-7`). -/
public theorem_wanted rainbowNumber_powDiff_of_even (p k : ℕ) [Fact p.Prime] (hk : Even k) :
    ((∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ k) →
      sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
        ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 3) ∧
    (¬ (∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ k) →
      sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
        ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 4)

end

end MetaMathlibExt
