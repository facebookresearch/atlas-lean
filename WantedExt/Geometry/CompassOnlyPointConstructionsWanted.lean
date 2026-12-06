/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Euclidean.CompassConstruction

@[expose] public section

set_option autoImplicit false

namespace EuclideanGeometry.CompassConstruction

/-- **Compass-only point constructions.** For a finite set `S` of points of the real
Euclidean plane containing two distinct points, `M(S)` consists exactly of the points marked
in a configuration reachable from `S` by finitely many compass-only moves, including zero moves.
Initially only `S` is marked and no circles are drawn. A move draws a circle with a marked
center through a different marked point, or marks any point in the nonempty finite intersection
of two previously drawn distinct circles. Tangencies and either point of a two-point
intersection are allowed; coincident circles supply no arbitrary points. No line-drawing,
arbitrary-point or limiting move is allowed, and the compass need not preserve its opening.

Sources: Euclid, *Elements*, Book I, [Postulate 3](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/post3.html),
D. E. Joyce's edition; Godfried Toussaint, *A new look at Euclid's second proposition*,
*The Mathematical Intelligencer* 15(3) (1993), 12–23, pp. 13 and 22;
Anton Petrunin, [*Euclidean plane and its relatives: a minimalist introduction*](https://arxiv.org/abs/1302.1630v25),
Chapter 19 §C; Vladimir Uspenskiy and Alexander Shen,
[*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1), §§2 and 4;
UCLA Math Circle, [*Mohr-Mascheroni Theorem*](https://circles.math.ucla.edu/circles/lib/data/Handout-275-319.pdf),
October 16, 2011, Theorem 1. -/
def_wanted compassOnlyPoints (S : Set Plane) (hfinite : S.Finite)
    (htwo : ∃ a ∈ S, ∃ b ∈ S, a ≠ b) :
    { M : Set Plane // ∀ p : Plane, p ∈ M ↔ Constructible S p }

end EuclideanGeometry.CompassConstruction
