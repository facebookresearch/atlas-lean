/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lucky cars and lucky spots in parking functions

Statements from Steve Butler, Kimberly Hadaway, Victoria
Lenius, Preston Martens, and Marshall Moats, "Lucky Cars and
Lucky Spots in Parking Functions", *Journal of Integer
Sequences* 29 (2026), Article 26.1.1
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Hadaway/had3.tex>).

Parking functions are MathlibExt's
`MetaMathlibExt.IsParkingFunction n f` for
`f : Fin n → Fin n` (zero-based: car `i` and spot `j` below
are the paper's `(i+1)`-st car and `(j+1)`-st spot). The
greedy parking outcome is `parkSpots`: cars arrive in order
and each takes the least free spot at or after its preference
(`nextFreeSpot`, defaulting to the preference itself when no
spot is free, which does not occur for parking functions). Car
`i` is *lucky* when it parks in its preferred spot
(`IsLuckyCar`), spot `j` is lucky when some car preferring it
parks there, and `q n i j`, `qInc n i j`, `qDec n i j` are the
paper's `q_n(i+1, j+1)`, `q_n^i(i+1, j+1)`, `q_n^d(i+1, j+1)`:
the numbers of (all, weakly increasing, weakly decreasing)
parking functions in which car `i` prefers spot `j` and is
lucky. Counts with possibly negative exponents are stated in
`ℚ` with `zpow`.

Two records are already proved in MathlibExt and are not
restated: Proposition 8 (Pollak's partial count) is
`MetaMathlibExt.pollak_partial_parking_functions_card`, and
Corollary 19 (expected lucky spots, weakly increasing case)
is
`MetaMathlibExt.expected_lucky_spots_weakly_increasing_parking_functions`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.LuckyCarBoundaryCounts
public import MathlibExt.Combinatorics.Enumerative.LuckyCarCountByCar
public import MathlibExt.Combinatorics.Enumerative.LuckyCarFactorialMoments
public import MathlibExt.Combinatorics.Enumerative.LuckyCarPrescriptions
public import MathlibExt.Combinatorics.Enumerative.LuckyCars
public import MathlibExt.Combinatorics.Enumerative.LuckyCarsDecreasing
public import MathlibExt.Combinatorics.Enumerative.LuckyCarsIncreasing

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

open MetaMathlibExt Polynomial

/-- **Number of parking functions in which the second spot is lucky.** Number cars and spots
$0, \dots, n-1$, and let $q_n(i, j)$ be the number of parking functions of length $n$ in which
car $i$ prefers spot $j$ and parks there. Then for every $n \ge 2$, in $\mathbb{Q}$,
$$\sum_{i=0}^{n-1} q_n(i, 1) = \frac{3}{4}(n + 1)^{n-1} - \frac{1}{4}(n - 1)^{n-1}.$$
Since at most one car parks in spot $1$, the left side is the number of parking functions of
length $n$ in which the second spot is lucky, that is, the car parking there preferred it.

Source: Steve Butler et al., "Lucky Cars and Lucky Spots in
Parking Functions", Theorem 12. -/
theorem_wanted sum_q_second_spot (n : ℕ) (hn : 2 ≤ n) :
    (∑ i : Fin n, (q n i ⟨1, hn⟩ : ℚ)) =
      3 / 4 * ((n + 1 : ℚ)) ^ (n - 1) -
        1 / 4 * ((n : ℚ) - 1) ^ (n - 1)

end MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted
