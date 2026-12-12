# Harmonic extensions of two quartics on the unit sphere

On the unit ball in $\mathbb R^3$, take Dirichlet data $g_1=x^4+y^4+z^4$ or $g_2=(x^2-y^2)^2$ on the unit sphere. Put $Q=x^2+y^2+z^2$ and $K=\tfrac4{21}(x^2+y^2-2z^2)$. The unique harmonic solutions continuous on the closed ball, displayed as sums of homogeneous harmonic polynomials, are

$$u_1=\frac35+\left(g_1-\frac35Q^2\right),\qquad u_2=\frac4{15}+K+\left(g_2-QK-\frac4{15}Q^2\right).$$

Here $g_1,g_2$ on the right denote the same quartic polynomials evaluated throughout the ball. The degree-two term is absent in the first solution but not in the second. In spherical coordinates write the unit direction as $(v,w,h)=(\sin\phi\cos\theta,\sin\phi\sin\theta,\cos\phi)$ and the radius as $\rho$. Set $k=\tfrac4{21}(1-3h^2)$. Then

$$\begin{aligned}u_1&=\tfrac35+\rho^4(v^4+w^4+h^4-\tfrac35),\\ u_2&=\tfrac4{15}+\rho^2k+\rho^4\big((v^2-w^2)^2-k-\tfrac4{15}\big).\end{aligned}$$

At the center the values are $3/5$ and $4/15$ respectively.

## Depends on

- [Squared radius polynomial](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/radius-sq.md): the squared radius is one on the boundary and is not set to one in the interior.
- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): harmonicity means the Euclidean Laplacian vanishes in the ball.

## Proof depends on

- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md): directly $\Delta Q^2=20Q$, $\Delta g_1=12Q$, $\Delta g_2=8(x^2+y^2)$ and $\Delta K=0$. The product rule gives $\Delta(QK)=14K$ because $\nabla Q=2(x,y,z)$ and $x\partial_xK+y\partial_yK+z\partial_zK=2K$. Consequently $14K+(4/15)20Q=8(x^2+y^2)$, so both quartic terms in parentheses are harmonic. At $Q=1$ each displayed solution agrees with its prescribed trace. Evaluating the homogeneous terms at the unit direction and multiplying by the corresponding power of $\rho$ gives the spherical formulas.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md): the Dirichlet uniqueness result applied with zero forcing on the bounded unit ball shows that the displayed extensions are the only ones in the stated class.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=289), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The boundary problem, decomposition and spherical-coordinate evaluation are posed as an exercise in Chapter 8, Problem 3(i–iii), data (d) and (l), printed p. 279.
