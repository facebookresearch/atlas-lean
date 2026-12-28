# First loss of classical regularity for quadratic Hamilton–Jacobi flow

Let $d\ge1$ and let $g\colon\mathbb R^d\to\mathbb R$ be smooth, nonconstant and $\mathbb Z^d$-periodic. Consider

$$
 u_t+\tfrac12|\nabla_x u|^2=0,\qquad u(x,0)=g(x).
$$

Set $m=\min_{y\in[0,1]^d}\lambda_{\min}(D^2g(y))$. Then $m<0$, and $T=-1/m$ is the maximal forward classical time in the periodic $C^2$ class: the classical solution, unique in the periodic $C^2$ class, is smooth for $0\le t<T$, but none extends through $T$ as a $C^2$ solution. The Hopf–Lax value

$$
 U(x,t)=\min_{y\in\mathbb R^d}\left\{g(y)+\frac{|x-y|^2}{2t}\right\}
$$

is still defined for all $t>0$. Before $T$ the minimizer is the unique $y$ satisfying $x=F_t(y):=y+t\nabla g(y)$, and $u=U$. For $A=D^2g(y)$,

$$
 D_x^2u(F_t(y),t)=A(I+tA)^{-1}.
$$

In particular, if $D^2g(y_*)v=mv$ for a unit $v$, the directional second derivative along $x=F_t(y_*)$ is exactly $-1/(T-t)$. For constant $g$, the solution is constant for all times instead.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the smoothness of $g$ and of the solution, and the $C^2$ class.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the gradients $\nabla g$, $\nabla_x u$ and the Hessians $D^2g$, $D_x^2u$.
- [Smallest eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-min.md): $\lambda_{\min}$ of the real symmetric matrix $D^2g(y)$.

## Proof depends on

- [Implicit function theorem](../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)

## Related topics

- [Viscosity solution of a first-order equation](is-viscosity-solution.md)
- [The Hopf–Lax formula](hopf-lax-is-viscosity-solution.md)

## Remarks

The source's claims beyond the statement above. Cannarsa, Cheng, Hong and Wei, *On the cut locus of Hamilton–Jacobi equations I: structure and propagation via the touching approach*, arXiv:2609.02879v1 (2 September 2026), Theorem 3.8, study the Hessian of a viscosity solution along a characteristic on the torus. Their matrix Riccati equation specializes to $\dot Q+Q^2=0$ for the quadratic Hamiltonian. Their estimate (Theorem 3.9 and Remark 3.6) is an upper bound, not the exact directional blow-up rate here. This source is an unrefereed preprint.

## Expansion

A good expansion links:

- a page stating that a smooth nonconstant $\mathbb Z^d$-periodic function has a Hessian eigenvalue that is negative somewhere, so that $m<0$;
- a page stating that for $0<t<T$ the map $F_t(y)=y+t\nabla g(y)$ is a bijection of $\mathbb R^d$ and its preimage of $x$ is the unique minimizer in the Hopf–Lax formula;
- a page stating that $u(x,t)=g(Y)+\frac t2|\nabla g(Y)|^2$ with $Y=F_t^{-1}(x)$ is a smooth periodic classical solution for $0\le t<T$, with $\nabla_xu=\nabla g(Y)$;
- a page stating that every classical solution continuous up to $t=0$ and $C^2$ for $t>0$ equals the Hopf–Lax value $U$;
- a page for the spectral theorem for real symmetric matrices (a real orthonormal eigenbasis), the real case of [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md);
- [Smallest eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-min.md);
- [Implicit function theorem](../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md);
- [Picard–Lindelöf theorem with an explicit existence interval](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md);
- [The Hopf–Lax formula](hopf-lax-is-viscosity-solution.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.1, (10.5.8), printed p. 318, for the form of the Hamilton–Jacobi equation, and Example 10.5.1, (10.5.12), printed p. 319, for the mechanical Hamiltonian; the equation above is the case of the identity inverse mass matrix and zero potential.

- Jeff Calder, *Lecture notes on viscosity solutions*, author PDF dated 30 July 2024, §6.2, for the Hopf–Lax representation of the unique viscosity solution. Nguyen Hoang, *Hopf-Lax formula and generalized characteristics*, arXiv:1309.2547v2 (18 December 2013), Theorem 4.1, gives $C^1$ regularity of the Hopf–Lax value under injectivity of the characteristic map, not the identification of the periodic classical solution proved here. J. Bec and K. Khanin, *Burgers turbulence*, arXiv:0704.1611v1, §3.1, gives qualitative background on breakdown; the explicit preshock time in §4 concerns one space dimension (not read; unverified).

The main result is derived here. In particular, the periodic lifespan and uniqueness, identification with the classical branch, integrated Hessian formula and exact most-negative curvature rate are established in the description.
