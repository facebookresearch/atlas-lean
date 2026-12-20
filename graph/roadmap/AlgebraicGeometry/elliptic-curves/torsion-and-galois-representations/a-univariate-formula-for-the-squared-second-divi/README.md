# A univariate formula for the squared second division polynomial

For a Weierstrass model with coefficients $a_1,a_2,a_3,a_4,a_6$ over a commutative ring, let $x,y$ be its affine coordinate classes. Set $b_2=a_1^2+4a_2$, $b_4=a_1a_3+2a_4$, and $b_6=a_3^2+4a_6$. In the coordinate ring, the square of the second division polynomial $2y+a_1x+a_3$ equals $4x^3+b_2x^2+2b_4x+b_6$.

## Idea

Reducing modulo the Weierstrass equation eliminates y from the square. The resulting expression is of degree at most three in x; its cubic coefficient 4 vanishes in characteristic two. It does not require division by two.

## Statements

- [The square of the second division polynomial](the-square-of-the-second-division-polynomial.md) — `WeierstrassCurve.Affine.CoordinateRing.mk_ψ₂_sq`.
