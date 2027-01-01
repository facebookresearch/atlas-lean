# Absolutely continuous spectrum of the free Laplacian

Let $n \ge 1$ and let $H_0 = -\Delta$ on $H^2(\mathbb R^n) \subset L^2(\mathbb R^n)$ be the [self-adjoint](self-adjointness-of-the-free-laplacian.md) negative Laplacian with its [spectral resolution](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md). For every $\psi \in L^2(\mathbb R^n)$, the scalar spectral measure $\mu_\psi$ of $H_0$ is purely [absolutely continuous](../../spectral-theory/spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md) with respect to [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md) on $\mathbb R$ and has density

$$d\mu_\psi(\lambda) = \chi_{[0, \infty)}(\lambda)\, \frac{1}{2} \lambda^{n/2 - 1} \left(\int_{S^{n-1}} |\widehat\psi(\sqrt{\lambda}\, \omega)|^2\, d^{n-1}\omega\right) d\lambda,$$

where $d^{n-1}\omega$ is surface measure on $S^{n-1}$ (counting measure on $\{\pm1\}$ when $n=1$).

In particular, the spectrum of $H_0$ is purely absolutely continuous and equals $[0, \infty)$: $\sigma(H_0) = \sigma_{\mathrm{ac}}(H_0) = [0, \infty)$ and $\sigma_{\mathrm{sc}}(H_0) = \sigma_{\mathrm{pp}}(H_0) = \emptyset$.

## Depends on

- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Angular-frequency Fourier transform in square mean](../../../harmonic-analysis/modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md), for the unitary normalization of $\widehat\psi$.
- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md), for the normalization of Lebesgue measure on the Borel sets of $\mathbb R$.
- [Polar coordinates for additive Haar measure](../../../harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md), for surface measure on the unit sphere.
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../../spectral-theory/spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md), for the three restrictions of $H_0$ whose spectra are denoted by $\sigma_{\mathrm{ac}}$, $\sigma_{\mathrm{sc}}$ and $\sigma_{\mathrm{pp}}$.

## Proof depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Free resolvent coefficient in momentum and energy variables](free-resolvent-coefficient-in-momentum-and-energy.md), for the two integral formulas for $\langle\psi,(H_0-zI)^{-1}\psi\rangle$.
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md), for the scalar integral of the bounded function $\lambda\mapsto(\lambda-z)^{-1}$ when $z$ is nonreal.
- [Recognizing a finite-measure Borel transform](../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/recognizing-a-finite-measure-borel-transform.md), for the upper half-plane characterization when $\psi\ne0$.
- [Two-sided Stieltjes inversion for a complex measure](../../../harmonic-analysis/integral-transforms/two-sided-stieltjes-inversion-for-a-complex-measure.md), for uniqueness from the Borel transform off the real axis (finite positive measures here; Teschl, 2014, §3.4, Theorems 3.22 and 3.23, pp. 123–124).
- [Absolute continuity of a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/with-density-absolutely-continuous.md)
- [The spectrum of a self-adjoint operator from its interval projections](../../spectral-theory/spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md)
- [Orthogonal decomposition by spectral type](../../spectral-theory/spectrum-of-self-adjoint-operators/orthogonal-decomposition-by-spectral-type.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 7.3, Theorem 7.17, Equations (7.33)–(7.34), p. 198.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., online edition posted with the permission of the AMS (PDF of 13 March 2018), read (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917).
