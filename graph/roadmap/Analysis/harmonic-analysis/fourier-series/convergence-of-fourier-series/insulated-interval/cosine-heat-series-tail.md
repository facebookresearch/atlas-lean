# Uniform tail bound for the cosine heat series

Let $L>0$ and $\kappa>0$ be real, and let $f:[0,L]\to\mathbb R$ be Lebesgue integrable. For integers $n\ge 0$, set

$$
q_n=\frac{n\pi}{L},\qquad a_n=\frac{2}{L}\int_0^L f(s)\cos(q_n s)\,ds.
$$

For every integer $N\ge 1$, real time $t>0$ and position $x\in[0,L]$, the tail

$$
R_N(x,t)=\sum_{n=N}^{\infty} a_n e^{-\kappa q_n^2 t}\cos(q_n x)
$$

converges absolutely. With $c=\kappa(\pi/L)^2$, it satisfies the bound

$$
|R_N(x,t)|\le \frac{2}{L}\left(\int_0^L |f(s)|\,ds\right)
\frac{e^{-cN^2t}}{1-e^{-c(2N+1)t}}.
$$

## Depends on

- [Cosine-series temperature field on an interval](cosine-series-temperature-field.md)
- [Neumann wavenumber on an interval](../../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/neumann-wavenumber.md)
- [Sealed-end cosine mode of a cable](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/cos-mode.md)
- [Cosine coefficient of a cable profile](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/mode-coeff.md): the unnormalised integral in $a_n$.
- [An integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Sealed-end modes are bounded by 1 in absolute value](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/abs-cos-mode-le.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Sum of a real geometric series](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [The Weierstrass bound for an indexed family](../../../../sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md)

## Expansion

Separate the coefficient estimate for integrable profiles from the truncation estimate for heat series with bounded coefficients.

## Sources

- The tail bound and absolute convergence are derived here. The coefficient and time conventions are those of the [cosine-series temperature field](cosine-series-temperature-field.md).
