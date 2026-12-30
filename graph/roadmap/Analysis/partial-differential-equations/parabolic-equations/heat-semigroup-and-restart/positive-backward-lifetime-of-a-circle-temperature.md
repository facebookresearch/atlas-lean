# Positive backward lifetime of a heat snapshot on the circle

On $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ let $H_s$ denote heat evolution with diffusivity $\kappa>0$ through time $s\ge0$: for $s>0$, $H_s\nu$ is the convolution of a finite measure $\nu$ with the circle heat law, the image modulo $2\pi$ of the probability density $(4\pi\kappa s)^{-1/2}e^{-x^2/(4\kappa s)}$ on $\mathbb R$, and $H_0$ is the identity. Observe a nonzero finite positive Borel measure $\mu$ with moments $c_k=\int e^{ik\theta}\,d\mu(\theta)$ and mass $m=c_0$. A positive ancestor at time $s$ is a finite positive measure $\nu$ such that $H_s\nu=\mu$. It need not have a density. For $N\ge1$ form the Hermitian Toeplitz matrix

$$
 Q_N(s)_{jk}= e^{\kappa(k-j)^2s}c_{k-j},\qquad 0\le j,k\le N.
$$

The first $N$ moments (and the mass) match those of $H_s\nu$ for some positive $\nu$ **if and only if** $Q_N(s)$ is positive semidefinite. When feasible one may use at most $\operatorname{rank} Q_N(s)$ atoms. Write $T_N=\sup\{s\ge0:Q_N(s)\succeq0\}$. The finite-data feasible times form $[0,T_N]$ if $T_N$ is finite, and all nonnegative times otherwise. Let $T=\sup\{s\ge0:\mu\text{ has a positive ancestor at time }s\}$, the full positive backward lifetime (the set contains $0$, and $T=\infty$ is allowed). The $T_N$ decrease to $T$: for finite $T$ there is exactly one positive ancestor at each $0\le s\le T$, **including $T$**, and none for $s>T$. Infinite lifetime occurs exactly for uniform data $\mu=m\,d\theta/(2\pi)$, whose ancestor at each time is itself.

For the snapshot $(m+2\operatorname{Re}(b e^{-i\theta}))\,d\theta/(2\pi)$ with $0<2|b|\le m$, one has

$$
 T=\frac1\kappa\log\frac{m}{2|b|},\qquad T_N-T=-\frac1\kappa\log\cos\frac{\pi}{N+2}.
$$

Thus even the *exact* finite-data tests can overestimate the lifetime; here the gap is $\pi^2/(2\kappa(N+2)^2)+O(\kappa^{-1}(N+2)^{-4})$ as $N\to\infty$, with an absolute implied constant.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md)
- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Spectral theorem for compact normal operators](../../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Positivity iff spectrum nonnegative](../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/positive-iff-spectrum-nonneg.md)

## Expansion

A good expansion links:

- a definition page for the circle heat evolution $H_s$: convolution of a finite measure on $\mathbb T$ with the image modulo $2\pi$ of the line heat density, with $H_0$ the identity;
- a definition page for the convolution of two finite measures on $\mathbb T$;
- a definition page for a positive semidefinite Hermitian matrix;
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the product rule $\widehat{\nu*G}(k)=\hat\nu(k)\hat G(k)$ of circle moments;
- nested nonempty closed subsets of a compact space have nonempty intersection;
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.3(c), printed p. 212, for periodic endpoint conditions. The main result is derived here.
