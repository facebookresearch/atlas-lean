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
- The product of an integrable function and a bounded almost everywhere strongly measurable function is integrable (Mathlib, `MeasureTheory.Integrable.bdd_mul`); the cosine is continuous (Mathlib, `Real.continuous_cos`).
- [Almost everywhere strong measurability on a measurable set of continuity](../../../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): for $s\mapsto\cos(q_ns)$ on $[0,L]$.
- The real exponential is positive, monotone, below $1$ exactly at negative arguments, turns sums into products and integer multiples into powers (Mathlib, `Real.exp_pos`, `Real.exp_le_exp`, `Real.exp_lt_one_iff`, `Real.exp_add`, `Real.exp_nat_mul`).
- A nonnegative series bounded termwise by a summable series is summable (Mathlib, `Summable.of_nonneg_of_le`), and a series whose terms are bounded in norm by a summable series has its sum bounded in norm by the sum of the bounds (Mathlib, `tsum_of_norm_bounded`).
- For integers $n\ge N\ge1$, $n^2\ge N^2+(2N+1)(n-N)$ (plain text).

## Expansion

- Formalize the uniform tail bound for the cosine heat series.

## Sources

- The tail bound and absolute convergence are derived here. The coefficient and time conventions are those of the [cosine-series temperature field](cosine-series-temperature-field.md).
