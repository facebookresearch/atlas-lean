/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnOddOdd

/-!
# Half-turn fixed tilings of odd square tori

For a positive odd side length and a permutation of the finite tile designs whose square is the
identity, the square formula is the odd-by-odd rectangular formula with equal side lengths.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38, equation (39) (p. 26),
  specializing Theorem 35, equation (32b) (p. 23).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt.SquareTorusHalfTurnOdd

/-- **Fixed tilings of the odd square torus under a half-turn.** Let $n$ be an odd positive
integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with $\sigma^2 = 1$,
and write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$. Let $S$ be the torus
shift sum of the half-turn cell map $r^2(x, y) = (-1-x, -1-y)$ on $(\mathbb{Z}/n\mathbb{Z})^2$,
that is, the sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^2(c + (a, b))) = \sigma(F(c))$ for every cell
$c$. Then $S = n^2 \, |T|^{(n^2-1)/2} \, t_1$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_r2_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR2 n n) σ =
      n ^ 2 * Fintype.card T ^ ((n ^ 2 - 1) / 2) * tileFixedCount σ 1 := by
  simpa only [pow_two] using rectangularTorus_r2_odd_odd n n σ hσ hn hn

end MetaMathlibExt.SquareTorusHalfTurnOdd
