# Harmonic extensions of three mixed monomials on the unit sphere

Prescribe $xyz$, $x^2yz$ or $x^3yz$ on the unit sphere in $\mathbb R^3$ and solve the Dirichlet problem for the Laplacian in the unit ball, in the class of harmonic functions continuous on its closure. Put $Q=x^2+y^2+z^2$. The three unique extensions, written as sums of homogeneous harmonic polynomials, are respectively

$$
\begin{aligned}
u_1 &= xyz,\\
u_2 &= \left(x^2yz-\tfrac17 Qyz\right)+\tfrac17 yz,\\
u_3 &= \left(x^3yz-\tfrac13 Qxyz\right)+\tfrac13 xyz.
\end{aligned}
$$

In spherical coordinates let $(a,b,c)=(\sin\phi\cos\theta,\sin\phi\sin\theta,\cos\phi)$ be the unit direction and $\rho$ the radius. The same three extensions are

$$
\rho^3abc,\qquad bc\left[\rho^4(a^2-1/7)+\rho^2/7\right],\qquad abc\left[\rho^5(a^2-1/3)+\rho^3/3\right].
$$

All three vanish at the center.

## Depends on

- [Squared radius polynomial](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/radius-sq.md): the squared radius is one on the boundary but variable in the interior.
- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): in the open ball, harmonicity requires the Euclidean Laplacian to vanish.

## Proof depends on

- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md): both $yz$ and $xyz$ have zero Laplacian. For a homogeneous harmonic polynomial $H$ of degree $m$, the product rule gives $\Delta(QH)=6H+4(x\partial_x+y\partial_y+z\partial_z)H=(4m+6)H$. Now $\Delta(x^2yz)=2yz$ and $\Delta(x^3yz)=6xyz$. With $H=yz$ or $xyz$ the divisors in the product rule are $14$ and $18$, so the corrections have coefficients $2/14=1/7$ and $6/18=1/3$. Each parenthesized term is therefore harmonic, and the added lower-degree terms restore the traces at $Q=1$. Evaluating a homogeneous term of degree $m$ at $\rho(a,b,c)$ multiplies its value at $(a,b,c)$ by $\rho^m$.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md): apply Dirichlet uniqueness with zero forcing to conclude that each polynomial is the only solution with its boundary trace.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=289), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The Dirichlet solutions, homogeneous harmonic terms and spherical-coordinate expressions are posed as an exercise in Chapter 8, Problem 3(i)–(iii), data (c), (g) and (j), printed p. 279.
