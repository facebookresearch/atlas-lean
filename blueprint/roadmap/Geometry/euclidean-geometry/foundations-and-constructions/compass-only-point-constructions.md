# Compass-only point constructions

Let $S$ be a finite set of points of $\mathbb R^2$ containing at least two distinct points. A finite compass-only construction from $S$ starts with these marked points and repeatedly performs one of the following operations:

1. Draw the circle centered at one marked point and passing through a different marked point.
2. Mark a point in the intersection of two previously drawn circles, provided that their intersection is nonempty and finite.

Write $M(S)$ for the set of points that can occur after finitely many such operations. Coincident circles do not allow arbitrary points to be marked; tangencies, which give a single intersection, are permitted. Either point of a two-point intersection can be marked. No line-drawing, arbitrary-point or limiting operation is allowed. The compass need not preserve its opening when moved.

The companion [straightedge-and-compass closure](straightedge-and-compass-closure.md) also permits drawing lines and intersecting them with lines or circles.

## Depends on

None. The ambient plane, circles and permitted finite operations are specified above.

## Proof depends on

None; this page defines the compass-only construction model.

## Sources

- Vladimir Uspenskiy and Alexander Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1), arXiv v1, May 31, 2018, §2, for finite point derivations, here restricted to circle operations.
- UCLA Math Circle, [*Mohr-Mascheroni Theorem*](https://circles.math.ucla.edu/circles/lib/data/Handout-275-319.pdf), October 16, 2011, the basic construction steps and Theorem 1, for the compass-only construction model. The worksheet uses a distance-transfer compass; the [Mohr–Mascheroni proof sketch](mohr-mascheroni-theorem.md) explains its equivalence to the collapsing-compass convention used here and handles tangencies.
