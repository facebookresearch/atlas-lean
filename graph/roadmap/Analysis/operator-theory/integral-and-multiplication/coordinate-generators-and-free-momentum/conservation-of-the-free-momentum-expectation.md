# Conservation of the free momentum expectation

Let $H_0=-\Delta$ be the self-adjoint free Laplacian on $L^2(\mathbb R^3;\mathbb C)$ with domain $H^2(\mathbb R^3;\mathbb C)$ and let $P_j$ be the self-adjoint coordinate momentum whose action on the Schwartz space is $-i\partial_{x_j}$. For Schwartz initial data $\psi_0$ and $\psi_t=e^{-itH_0}\psi_0$, the momentum expectation satisfies

$$\langle\psi_t,P_j\psi_t\rangle=\langle\psi_0,P_j\psi_0\rangle\qquad(t\in\mathbb R).$$

In particular its time derivative is zero. The physical expectation uses a unit vector, but the quadratic-form identity does not require normalization.

## Depends on

- [The unitary exponential of a self-adjoint operator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Self-adjointness of the free Laplacian](../free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Coordinate translation generator and its spectral type](coordinate-translation-generator-and-its-spectral-type.md)

## Proof depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../../../harmonic-analysis/dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md): the free multiplier is $e^{-it|p|^2}$ in angular frequency. It preserves Schwartz data and commutes with multiplication by $p_j$; this realizes the commutation in (8.5) on the stated space.
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): Teschl obtains (8.6) by differentiating the expectation and using $[H_0,P_j]\psi=0$ on the invariant Schwartz space, (8.5). An independent check by Plancherel gives $\langle\psi_t,P_j\psi_t\rangle=\int p_j|\widehat\psi_0(p)|^2\,dp$, since the free phases cancel.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=220), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.1, (8.5)–(8.6), p. 208, after the identification of the translation generator in (8.4); see also the strongly commuting-observable statement of Theorem 8.1, (8.7), p. 208.
