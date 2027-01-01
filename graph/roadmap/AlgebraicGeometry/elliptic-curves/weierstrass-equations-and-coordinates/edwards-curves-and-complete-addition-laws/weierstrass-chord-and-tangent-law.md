# The chord-and-tangent group law on a Weierstrass curve

Let $k$ be a field with decidable equality and let $a_1,a_2,a_3,a_4,a_6\in k$. The nonsingular affine $k$-points of

$$
y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6
$$

together with the point at infinity $O$ form an abelian group under the following law. An affine solution is nonsingular if at least one partial derivative of the difference of the two sides is nonzero there.

The identity is $O$, and the inverse of $(x,y)$ is $(x,-y-a_1x-a_3)$. Two nonsingular affine points $(x_1,y_1)$ and $(x_2,y_2)$ sum to $O$ if $x_1=x_2$ and $y_1=-y_2-a_1x_2-a_3$. Otherwise their sum is $(x_3,y_3)$, where the chord or tangent has slope

$$
\ell=\begin{cases}
(y_1-y_2)/(x_1-x_2) & x_1\ne x_2,\\
(3x_1^2+2a_2x_1+a_4-a_1y_1)/(2y_1+a_1x_1+a_3) & x_1=x_2,
\end{cases}
$$

and the coordinates are

$$
x_3=\ell^2+a_1\ell-a_2-x_1-x_2,\qquad
y_3=\ell(x_1-x_3)-y_1-a_1x_3-a_3.
$$

## Sources

- Mathlib, [`WeierstrassCurve.Affine.Point.instAddCommGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean#L805 "WeierstrassCurve.Affine.Point.instAddCommGroup").
