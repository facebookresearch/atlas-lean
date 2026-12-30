# Heat evolution of finite measures on the circle

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ and $\kappa>0$. For $s>0$ let the *circle heat law* $\gamma_s$ be the image under $\mathbb R\to\mathbb T$ of the probability measure on $\mathbb R$ with the density $(4\pi\kappa s)^{-1/2}e^{-x^2/(4\kappa s)}$, and let $\gamma_0=\delta_0$. For a finite positive Borel measure $\nu$ on $\mathbb T$ and $s\ge0$ let the *heat evolution* of $\nu$ through time $s$ with diffusivity $\kappa$ be the [convolution](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/convolution-of-measures-on-the-circle.md)

$$
H_s\nu=\nu*\gamma_s .
$$

Write $\hat\nu_k=\int_{\mathbb T}e^{ikx}\,d\nu(x)$.

1. $H_s\nu$ is a finite positive Borel measure with the same total mass as $\nu$, and $H_0\nu=\nu$.
2. $\widehat{(H_s\nu)}_k=e^{-\kappa k^2s}\,\hat\nu_k$ for all $k\in\mathbb Z$.
3. $H_s(H_t\nu)=H_{s+t}\nu$ for $s,t\ge0$.
4. If $H_s\nu=H_s\nu'$ for finite positive Borel measures $\nu,\nu'$ and some $s\ge0$, then $\nu=\nu'$.
5. For $s>0$ the measure $\gamma_s$ has the density $\sum_{k\in\mathbb Z}e^{-\kappa sk^2}e^{ikx}$ with respect to $dx/(2\pi)$. This is the [heat kernel on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/heat-kernel-on-the-circle.md) for diffusivity one at the time $\kappa s$.

## Depends on

- [Convolution of finite measures on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/convolution-of-measures-on-the-circle.md)
- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md)
- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md), for the image measure
- [Heat kernel on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/heat-kernel-on-the-circle.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md), for the coefficients of $\gamma_s$
- The integral against an image measure: $\int g\,d(f_*\mu)=\int g\circ f\,d\mu$ (Mathlib, `MeasureTheory.integral_map`)
- [Fourier coefficients determine a finite measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coefficients-determine-a-measure-on-the-circle.md), for items 3–5
- [Summable exp neg mul sq](../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md) and [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for the uniform convergence of the series in item 5
- [Orthonormality of the circle characters](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md), for its Fourier coefficients

## Expansion

Look for the heat semigroup on measures on the circle in a textbook and cite it with an exact locator.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021, §6.1.3(c), printed p. 212, for periodic endpoint conditions, as background.

The statement in this form and its proof are derived here.
