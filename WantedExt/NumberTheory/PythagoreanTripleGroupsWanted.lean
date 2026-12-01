/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.IntPythagoreanTriples
public import MathlibExt.NumberTheory.PythagoreanTripleGroupsPythagoreanCathetusProduct
public import MathlibExt.NumberTheory.RatPythagoreanTriplesCommGroup

namespace MetaMathlibExt

@[expose] public section


/-- **Amato's group law on rational points of the unit circle.** Let
$P = \{(x, y) \in \mathbb{Q}^2 : x \neq 0,\ x^2 + y^2 = 1\}$ and let $\odot$ be Amato's product
$(x, y) \odot (x', y') = (x x' / (1 + y y'), (y + y') / (1 + y y'))$. Then $(1, 0) \in P$; for all
$p, q \in P$ we have $p \odot q \in P$; $\odot$ is associative and commutative on $P$; for every
$(x, y) \in P$ we have $(x, y) \odot (1, 0) = (x, y)$ and $(x, y) \odot (x, -y) = (1, 0)$; and $P$
is infinite.

$P$ is the set of points $(a/c, b/c)$ coming from primitive Pythagorean triples $(a, b, c)$ with
$a \neq 0$: writing a rational point of the unit circle over its reduced common denominator gives
a primitive triple. Rules (II) and (III) of (14) in the source concern fraction representatives
and hold automatically in $\mathbb{Q}$.

Source: Roberto Amato, *Groups and Monoid in the Set of Pythagorean Triples*, INTEGERS 24 (2024),
Article A5, Theorem 4 (`integers-2024-A5-thm-4`). -/
public theorem_wanted unitCircleRat_commGroup :
    let P : Set (ℚ × ℚ) := {p | p.1 ≠ 0 ∧ p.1 ^ 2 + p.2 ^ 2 = 1}
    (1, 0) ∈ P ∧
      (∀ p ∈ P, ∀ q ∈ P, unitCircleRatMul p q ∈ P) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P,
        unitCircleRatMul (unitCircleRatMul p q) r = unitCircleRatMul p (unitCircleRatMul q r)) ∧
      (∀ p ∈ P, ∀ q ∈ P, unitCircleRatMul p q = unitCircleRatMul q p) ∧
      (∀ p ∈ P, unitCircleRatMul p (1, 0) = p) ∧
      (∀ p ∈ P, unitCircleRatMul p (p.1, -p.2) = (1, 0)) ∧
      P.Infinite

end

end MetaMathlibExt
