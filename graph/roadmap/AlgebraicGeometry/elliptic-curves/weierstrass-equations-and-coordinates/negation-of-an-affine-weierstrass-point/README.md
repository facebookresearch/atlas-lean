# Negation of an affine Weierstrass point

Write the affine Weierstrass equation over a commutative ring as $y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6$. Here a point is nonsingular when it satisfies the equation and at least one of the two first partial derivatives of its defining polynomial is nonzero at that point. For such a point $(x,y)$, negation gives the affine point $(x,-y-a_1x-a_3)$.

## Idea

Negation fixes the x-coordinate. The linear correction to the y-coordinate matters for a general Weierstrass equation, particularly when it has not been put into a short form.

## Statements

- [The coordinates of the negative point](the-coordinates-of-the-negative-point.md) — `WeierstrassCurve.Affine.Point.neg_some`.

## In Mathlib

- [The polynomial expression for the new y-coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Formula.lean#L120 "WeierstrassCurve.Affine.negY")
