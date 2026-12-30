# Fourier realization of the negative Laplacian

On complex $L^2(\mathbb R^n)$, $n\ge1$, take $H_0u=-\sum_{j=1}^n\partial_j^2u$ with domain $H^2(\mathbb R^n)$: the derivatives through order two are weak derivatives in $L^2$. Under the unitary Fourier transform with phase $e^{-ix\cdot\xi}$, $H_0$ becomes multiplication by $|\xi|^2$ on its maximal domain. In particular, the transformed domain and action are

$$
\mathcal F D(H_0)=\{v\in L^2(\mathbb R^n):|\xi|^2v(\xi)\in L^2(\mathbb R^n)\},\qquad
\widehat{H_0u}(\xi)=|\xi|^2\widehat u(\xi)\quad(u\in D(H_0)).
$$

## Depends on

- [Euclidean space $\mathbb R^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): complex $L^2$ for Lebesgue measure.
- [Sobolev space $W^{k,p}(\mathbb R^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the $W^{2,2}$ condition on the real and imaginary parts of $u$.
- [Angular-frequency Fourier transform in square mean](../../../harmonic-analysis/modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md): the kernel $(2\pi)^{-n/2}e^{-ix\cdot\xi}$ on Schwartz functions.
- [Fourier multiplier on its maximal $L^2$ domain](fourier-multiplier-on-its-maximal-domain.md)
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Weak derivative of order `m` on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Weak Laplacian on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md)
- [Unitary Equiv](../../../operator-algebras/hilbert-c-star-modules/unitary/unitary-equiv.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Fourier transform on the Schwartz space](../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](../../../function-spaces/fourier-sobolev-spaces/weighted-fourier-realization.md): unitarity at $s=0$ and the Fourier weight $|\xi|^2$ at $s=2$.
- [Fourier formula for weak derivatives in $H^s(\mathbb R^n)$](../../../function-spaces/fourier-sobolev-spaces/fourier-formula-for-weak-sobolev-derivatives.md): all weak derivatives through order two for $u$ in the Fourier-defined $H^2$, including the mixed partials.
- [Sequential density of the inclusions between test spaces](../../../distributions/spaces-of-test-functions/sequential-density-of-the-inclusions-between-test-spaces.md): density of $C_c^\infty$ in the Schwartz topology.
- [Continuity of partial derivatives on Schwartz space](../../../distributions/tempered-distributions/definitions-and-examples/differentiation-is-continuous-on-schwartz-space.md)
- [Fourier transform of mixed partial derivatives of a Schwartz function](../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-transform-of-schwartz-mixed-partials.md): the multiplier $-\xi_j^2$ for a pure second derivative of a Schwartz test function.
- [Almost-everywhere uniqueness of the function defining a regular tempered distribution](../../../distributions/tempered-distributions/definitions-and-examples/regular-distribution-determines-function.md)

## Expansion

Attach the Fourier differentiation identity for weak derivatives, Teschl §7.2, (7.21)–(7.23), p. 195.

The missing direction is the identity $\widehat{\partial_j^2 u}(\xi)=-\xi_j^2\widehat u(\xi)$ almost everywhere for each $1\le j\le n$ and $u\in D(H_0)$, assuming only the weak-derivative definition of the domain.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.3, (7.28)–(7.32), pp. 197–198; §7.2, (7.19), p. 194, and (7.21)–(7.23) with the discussion following them, p. 195.
