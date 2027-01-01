# The polynomial ΨSqₙ of a Weierstrass curve has degree at most n² − 1

Let $W\colon Y^2+a_1XY+a_3Y=X^3+a_2X^2+a_4X+a_6$ be a Weierstrass curve over a commutative ring $R$; no nonsingularity is assumed. Let $\psi_n\in R[X,Y]$, $n\in\mathbb Z$, be its division polynomials, as on [The polynomial Φₙ of a Weierstrass curve has degree n²](degree-of-phi-n.md), and let $\Psi\mathrm{Sq}_n\in R[X]$ be the polynomial in $X$ alone that is congruent to $\psi_n^2$ modulo the Weierstrass equation of $W$; it is unique because $1$ and $Y$ form a basis of the coordinate ring of $W$ over $R[X]$ ([The decomposition `f = p(x) + q(x) y`](../../weierstrass-equations-and-coordinates/weierstrass-curves/functions-with-a-pole-of-order-at-most-three-at/exists-unique-eq-add-mul-affine-y.md)). Then for every integer $n$

$$
\deg\Psi\mathrm{Sq}_n\le n^2-1 ,
$$

where the zero polynomial is given degree $0$ and, for $n=0$, the bound $n^2-1$ is read as $0$.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 5: Isogeny kernels and division polynomials](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf), Corollary 5.23, for $n\gt 0$ on curves $y^2=x^3+Ax+B$.
- Pinned formal statement: [WeierstrassCurve.natDegree_ΨSq_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Degree.lean#L347 "WeierstrassCurve.natDegree_ΨSq_le").
