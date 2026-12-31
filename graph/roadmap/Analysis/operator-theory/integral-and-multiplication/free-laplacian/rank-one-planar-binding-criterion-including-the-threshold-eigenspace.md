# Rank-one planar binding criterion including the threshold eigenspace

Let $g\in C_c^\infty(\mathbb R^2;\mathbb C)$ be nonzero. Use momentum coordinates for the unitary Fourier transform with phase $e^{-ix\cdot p}$. On $L^2(\mathbb R^2,dp)$, with inner product linear in the second argument, set for $\lambda\ge 0$

$$
(H_\lambda u)(p)=|p|^2u(p)-\lambda g(p)\langle g,u\rangle,\qquad
D(H_\lambda)=\{u\in L^2:|p|^2u\in L^2\}.
$$

Using ordinary arclength $d\omega$ on the unit circle, put

$$
f(s)=\frac12\int_{S^1}|g(\sqrt{s}\,\omega)|^2\,d\omega\quad(s\ge 0),\qquad
I(E)=\int_0^\infty\frac{f(s)}{s+E}\,ds\quad(E>0).
$$

Write $I(0+)=\lim_{E\downarrow 0}I(E)$ and $\lambda_c=1/I(0+)$, with $1/\infty=0$. The threshold $\lambda_c$ is zero if $g(0)\ne 0$ and strictly positive if $g(0)=0$.

For $0\le\lambda\le\lambda_c$ the negative spectrum of $H_\lambda$ is empty. For $\lambda>\lambda_c$ it consists of one simple eigenvalue $-E$, where $E$ is the unique positive solution of $\lambda I(E)=1$. Its eigenspace is spanned by $p\mapsto g(p)/(|p|^2+E)$.

At $\lambda=\lambda_c$, zero is an eigenvalue if and only if $g(0)=0$ and $\nabla g(0)=0$, where the derivatives are in the two real coordinates. In that case the zero eigenspace is the line spanned by $p\mapsto g(p)/|p|^2$ up to equality almost everywhere. This includes profiles vanishing on a neighborhood of the origin.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)

## Proof depends on

- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md) and [Bounded invertibility of the shifted free Laplacian](free-laplacian-resolvent-bounded-invertibility.md) for the free operator at $-E<0$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) and [Spectrum of the operator $z \mapsto \langle y, z \rangle\,x$ on a Hilbert space](../../spectral-theory/spectrum-of-rank-one-operators/spectrum-rank-one.md) for the bounded rank-one factor.
- [The radial factor in the plane integral](../../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md) and [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md) for the scalar integrals.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md) and [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) for the limits and range of $I$.
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md) for the circular average at zero.

## Expansion

Separate invertibility at negative energy from the domain test at zero. For the former, isolate the bounded factor after shifting the free multiplier. For the latter, compare the first and second inverse moments of $f$ using the angular average of the squared linear term of $g$.

## Sources

The binding criterion and eigenspace descriptions are derived here. For the conventions only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), free operator, Fourier domain and spectral measure, §7.3, (7.31)–(7.34), p. 198 (not read; unverified), and rank-one perturbation, §6.1, Problem 6.4, p. 160 (not read; unverified).
