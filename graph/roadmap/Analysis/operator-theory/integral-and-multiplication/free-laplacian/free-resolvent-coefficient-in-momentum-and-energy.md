# Free resolvent coefficient in momentum and energy variables

Let $n\ge 1$ and let $H_0=-\Delta$ with domain $H^2(\mathbb R^n)$ in complex $L^2(\mathbb R^n)$. Take the inner product linear in its second argument. For $\psi\in L^2(\mathbb R^n)$, write $\widehat\psi$ for the unitary Fourier transform with kernel $(2\pi)^{-n/2}e^{-ix\cdot\xi}$ on Schwartz functions.

Use a measurable representative of $\widehat\psi$. For almost every $\lambda>0$ put

$$
\rho_\psi(\lambda)=\frac{\lambda^{n/2-1}}{2}
  \int_{S^{n-1}}|\widehat\psi(\sqrt\lambda\,\omega)|^2\,d\sigma(\omega),
$$

where $\sigma$ is surface measure on the unit sphere, counting measure on $\{-1,1\}$ when $n=1$. Set $\rho_\psi=0$ on $(-\infty,0]$. For every $z\in\mathbb C\setminus\mathbb R$ the diagonal resolvent coefficient satisfies

$$
\langle\psi,(H_0-zI)^{-1}\psi\rangle
=\int_{\mathbb R^n}\frac{|\widehat\psi(\xi)|^2}{|\xi|^2-z}\,d\xi
=\int_{\mathbb R}\frac{\rho_\psi(\lambda)}{\lambda-z}\,d\lambda.
$$

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md), for the resolvent convention.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Angular-frequency Fourier transform in square mean](../../../harmonic-analysis/modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md)
- [Lebesgue measure on $\mathbb R^n$](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md), for the normalization of $d\lambda$.
- [Polar coordinates for additive Haar measure](../../../harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md), for the angular measure associated with Euclidean volume.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Bounded invertibility of the shifted free Laplacian](free-laplacian-resolvent-bounded-invertibility.md), for the Fourier multiplier of the resolvent.
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md), with the unitary rescaling from cycle to angular frequency.
- [Polar coordinates for additive Haar measure](../../../harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md), for the radial factor $r^{n-1}\,dr$.
- [Almost-everywhere properties pass to almost every section](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/almost-everywhere-properties-pass-to-almost-every-section.md), for independence of the representative at almost every radius.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the nonnegative square modulus.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md), for the energy coordinate $\lambda=r^2$ on $(0,\infty)$.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.3, proof of Theorem 7.17, including (7.34), p. 198.
