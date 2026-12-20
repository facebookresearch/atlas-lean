# All Floquet spectra from one unmarked cell spectrum

Let $V$ be a real bounded measurable $L$-periodic potential, $L>0$. For an angle $\phi$ let $H_\phi=-d^2/dx^2+V$ act on complex $L^2(0,L)$ with domain

$$\{u\in H^2(0,L):u(L)=e^{i\phi}u(0),\quad u'(L)=e^{i\phi}u'(0)\}.$$

The only data are the entire eigenvalue list $\lambda_1\le\lambda_2\le\cdots$ **with multiplicities** for one such operator $H_\theta$. Neither $L$ nor $\theta$ is supplied. Energy units are fixed by the coefficient one of $-d^2/dx^2$. These data determine the length of the measured cell and the twist up to conjugation:

$$L=\lim_{j\to\infty}\frac{\pi j}{\sqrt{\lambda_j}},\qquad \cos\theta=\lim_{j\to\infty}\cos(L\sqrt{\lambda_j}).$$

Only the eventually positive eigenvalues are used here, and the second limit uses the exact recovered length. The cell need not be a *least* period of $V$.

Write $M(z)$ for the matrix transporting $(u,u')$ from zero to $L$ for $-u''+Vu=zu$. Use the **full trace** discriminant $\Delta(z)=\operatorname{tr}M(z)$, not the half trace. It is recovered for every complex $z$ by

$$\Delta(z)=2\cos\theta+\lim_{k\to+\infty}e^{kL}\prod_{j=1}^{\infty}\frac{\lambda_j-z}{\lambda_j+k^2}.$$

First take the infinite product at each fixed sufficiently large $k$, then the displayed limit, locally uniformly in $z$. This also works when the data include zero or negative levels. For **every** $\phi$, the zeros of $\Delta(z)-2\cos\phi$, with their orders, are precisely the cell eigenvalues with their spectral multiplicities, including at periodic and antiperiodic edges. In particular all the twisted spectra, not just the band set, are determined. The underlying potential need not be determined even up to translation or reflection.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): $M(z)$ is the value at $x=L$ of the principal matrix $Y(x,z)$, $Y(0,z)=I$, in the Cauchy coordinates $(u,u')$. The coefficient is bounded measurable, so solutions and the matrix identities in $x$ are understood in the absolutely continuous sense.
- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/periodic-schrodinger-floquet-monodromy.md): the discriminant here is the full trace in the one-dimensional Schrödinger convention. The phase $\phi$ is across the whole cell, not the wave number $\phi/L$.
- [Sobolev space $H^1(U)$](../../partial-differential-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): on the bounded interval, $u\in H^2$ means that both $u$ and its weak first derivative belong to $H^1$. The endpoint values in the domain are those of the absolutely continuous representatives, as in [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../partial-differential-equations/weak-solutions-of-elliptic-equations/weak-h10.md).

## Proof depends on

- [Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../operator-theory/spectral-theory/trace-class-ideal-and-cyclic-trace.md)
- [Gronwall inequality in integral form](../gronwall-inequality/gronwall-inequality-integral-form.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/polar-decomposition-of-closed-operators.md)

## Expansion

A good expansion links:

- A page for existence, uniqueness and entire dependence on $z$ of the transfer matrix of $-u''+Vu=zu$ with a bounded measurable coefficient (Teschl, §9.1, Theorem 9.1, printed pp. 218–219).
- A page stating that the eigenvalues of $H_\phi$ are the zeros of $\Delta(z)-2\cos\phi$, each eigenspace having the dimension of $\ker(M(z)-e^{i\phi}I)$.
- A page stating that $H_\phi$ is self-adjoint and bounded below, with a resolvent given by a continuous twisted Green kernel.
- A page comparing the ordered eigenvalues of two self-adjoint operators with compact resolvent that differ by a bounded operator of norm at most $Q$ (Teschl, Corollary 4.13, printed p. 141).
- A page stating that a positive trace-class integral operator on $L^2(0,L)$ with continuous kernel has trace equal to the integral of the kernel on the diagonal.
- A page for Jacobi's formula for the derivative of the determinant of a holomorphic matrix-valued function.
- A page for locally uniformly convergent infinite products of holomorphic functions, with their zeros and orders.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md).
- A page stating that the two products of a first-order factorization have the same nonzero eigenvalues with the same multiplicities (Teschl, Theorem 8.6, printed p. 214).

## Related topics

- [Stability of Hill's equation from its discriminant](stability-of-hill-s-equation-from-its-discriminant.md): that stability criterion uses half the monodromy trace. The discriminant here is the full trace, and the question is its recovery from one fiber.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.2, (9.26), printed p. 224, for an example of coupled phase conditions, and Problem 2.31, printed p. 96, for the absolutely continuous representative of a weakly differentiable function, which gives the endpoint values in the domain.

The main result is derived here.
