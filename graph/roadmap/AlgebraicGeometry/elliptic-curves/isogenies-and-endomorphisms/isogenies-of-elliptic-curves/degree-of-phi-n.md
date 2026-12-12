# The polynomial Φₙ of a Weierstrass curve has degree n²

Let $W\colon Y^2+a_1XY+a_3Y=X^3+a_2X^2+a_4X+a_6$ be a Weierstrass curve over a commutative ring $R$ in which $1\ne0$; no nonsingularity is assumed. Put $b_2=a_1^2+4a_2$, $b_4=2a_4+a_1a_3$, $b_6=a_3^2+4a_6$ and $b_8=a_1^2a_6+4a_2a_6-a_1a_3a_4+a_2a_3^2-a_4^2$. The division polynomials $\psi_n\in R[X,Y]$, $n\in\mathbb Z$, of $W$ form the normalised elliptic divisibility sequence, built by a recursion without division in which $\psi_n$ is $\psi_2$ times a polynomial in $X$ and $\psi_2^4$ for even $n$ and such a polynomial for odd $n$, with initial values

$$
\psi_0=0,\quad \psi_1=1,\quad \psi_2=2Y+a_1X+a_3,\quad \psi_3=3X^4+b_2X^3+3b_4X^2+3b_6X+b_8,
$$

$$
\psi_4=\psi_2\bigl(2X^6+b_2X^5+5b_4X^4+10b_6X^3+10b_8X^2+(b_2b_8-b_4b_6)X+(b_4b_8-b_6^2)\bigr);
$$

it satisfies, for every integer $m$,

$$
\psi_{2m+1}=\psi_{m+2}\psi_m^3-\psi_{m-1}\psi_{m+1}^3,\qquad \psi_2\,\psi_{2m}=\psi_m\bigl(\psi_{m+2}\psi_{m-1}^2-\psi_{m-2}\psi_{m+1}^2\bigr),\qquad \psi_{-m}=-\psi_m .
$$

Put $\phi_n=X\psi_n^2-\psi_{n+1}\psi_{n-1}$. Let $\Phi_n\in R[X]$ be the polynomial in $X$ alone that is congruent to $\phi_n$ modulo the Weierstrass equation of $W$; it is unique because $1$ and $Y$ form a basis of the coordinate ring of $W$ over $R[X]$ ([The decomposition `f = p(x) + q(x) y`](../../weierstrass-equations-and-coordinates/weierstrass-curves/functions-with-a-pole-of-order-at-most-three-at/exists-unique-eq-add-mul-affine-y.md)). Then for every integer $n$

$$
\deg\Phi_n=n^2 .
$$

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 5: Isogeny kernels and division polynomials](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf), Lemma 5.22, for $n\gt 0$ on curves $y^2=x^3+Ax+B$.
- Pinned formal statement: [WeierstrassCurve.natDegree_Φ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Degree.lean#L438 "WeierstrassCurve.natDegree_Φ").
