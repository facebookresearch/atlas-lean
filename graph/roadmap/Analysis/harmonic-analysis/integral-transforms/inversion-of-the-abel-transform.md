# Inversion of the Abel transform

Let $\rho : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $(0, \infty)$ and have compact support in $\mathbb{R}$; the support may contain $0$, where no regularity is assumed. The Abel transform of $\rho$, the integral of the spherically symmetric function $x \mapsto \rho(\|x\|)$ along a line at distance $|R|$ from the centre, is

$$\Sigma(R) = \int_{-\infty}^{\infty} \rho\bigl(\sqrt{R^2 + z^2}\bigr)\,dz,$$

a Bochner integral, taken to be $0$ when the integrand is not integrable. Then for every $r > 0$,

$$\rho(r) = -\frac{1}{\pi} \int_r^\infty \frac{\Sigma'(R)}{\sqrt{R^2 - r^2}}\,dR,$$

where $\Sigma'$ is the derivative of $\Sigma$, taken to be $0$ at any point where $\Sigma$ is not differentiable, and the integral over the open interval $(r, \infty)$ is a Bochner integral, taken to be $0$ when the integrand is not integrable.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): its case of a real parameter gives the derivative of $\Sigma$.
- [The radial factor in the plane integral](../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md): the integral over the plane after the substitution $R = \sqrt{r^2 + w^2}$.

## Background

- [Herglotz–Wiechert seismic velocity Abel inversion](../../../EarthScience/geophysical-data-and-inversion/seismic-and-electromagnetic-inverse-theory/herglotz-wiechert-seismic-abel-inversion.md): a different Abel-type inversion, of seismic travel times.

## Sources

- R. N. Bracewell, *The Fourier Transform and Its Applications*, 3rd ed., McGraw-Hill, 2000 (not read; unverified).
