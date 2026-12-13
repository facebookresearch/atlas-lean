/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Unit-distance pairs from two orthogonal circles

For every `n ≥ 1` there is an `n`-point set `P ⊆ ℝ⁴` with at least `2⌊n/2⌋⌈n/2⌉`
ordered pairs at Euclidean distance one: the two-orthogonal-circles construction
(Lenz, via Swanepoel Section 1).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Metric

@[expose] public section

namespace MathlibExt.Geometry.OrthogonalCirclesUnitDistancesWanted

/-!
# Unit-distance pairs from two orthogonal circles

K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput.
Geom. 41 (2009), 1-27, Section 1, https://doi.org/10.1007/s00454-008-9082-x. Section 1 of
the author's manuscript, https://arxiv.org/abs/0707.0213, credits the orthogonal-circle
construction to Lenz.

Splitting `n` points over two orthogonal circles in `ℝ⁴` yields an `n`-point set with at
least `2⌊n/2⌋⌈n/2⌉` ordered pairs at distance `1`. The count is stated with MathlibExt's
`unitDistNum` (unordered pairs, half the ordered count), so the bound reads
`⌊n/2⌋⌈n/2⌉ ≤ unitDistNum P` with `⌊n/2⌋ = n / 2` and `⌈n/2⌉ = (n + 1) / 2` in `ℕ`.
-/

/-- **Unit-distance pairs from two orthogonal circles.** For every natural number $n \ge 1$ there
is a set $P$ of exactly $n$ points in $\mathbb{R}^4$ with at least $\lfloor n/2 \rfloor \lceil n/2
\rceil$ unordered pairs of points of $P$ at distance exactly $1$, equivalently at least
$2\lfloor n/2 \rfloor \lceil n/2 \rceil$ ordered pairs.

Source: K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput.
Geom. 41 (2009), 1-27, Section 1, https://doi.org/10.1007/s00454-008-9082-x; author's manuscript,
Section 1, https://arxiv.org/abs/0707.0213, which credits the orthogonal-circle construction to
Lenz. -/
public theorem_wanted orthogonal_circles_unit_distances :
    ∀ n : ℕ, 1 ≤ n →
      ∃ P : Finset (EuclideanSpace ℝ (Fin 4)),
        P.card = n ∧ (n / 2) * ((n + 1) / 2) ≤ unitDistNum P

end MathlibExt.Geometry.OrthogonalCirclesUnitDistancesWanted
