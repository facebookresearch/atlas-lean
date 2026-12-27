# Regularity without boundary accessibility

Let $b(x)=0$ and $a(x)=x^2(1-x)^2$ on $(0,1)$, with generator
$L f=b f'+a f''/2$. These coefficients satisfy the standing
[regularity hypotheses](../is-regular-diffusion.md): $a$ is continuous and
strictly positive in the interior, and $b/a=0$ is continuous there and
integrable on $[0,1]$, with zero values assigned at the endpoints.
The scale density is $\psi(x)=1$. For $0\le p\le 1$, the
[scale function](../scale-function.md) and [Dirichlet ratio](../fixation-prob.md)
are

$$
S(p)=\int_0^p\psi(y)\,dy=p,\qquad u(p)=S(p)/S(1)=p.
$$

Set $c=1/2$. For $0<x<1$, write $m$ for the canonical
[speed density](../../scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
and $w$ for the speed density in Sezer's iterated tests:

$$
m(x)=\frac{2}{a(x)\psi(x)}=\frac{2}{x^2(1-x)^2},
\qquad w(x)=\frac{1}{a(x)\psi(x)}.
$$

The accessibility integrals $\Sigma$ and entrance integrals $N$ below are
nonnegative Lebesgue integrals over open intervals, with values in $[0,\infty]$.
Both tests at $1$ are infinite:

$$
\Sigma_1=\int_c^1(S(1)-S(x))m(x)\,dx=+\infty,
\qquad N_1=\int_c^1(S(x)-S(c))m(x)\,dx=+\infty.
$$

Both tests at $0$ are infinite as well:

$$
\Sigma_0=\int_0^c(S(x)-S(0))m(x)\,dx=+\infty,
\qquad N_0=\int_0^c(S(c)-S(x))m(x)\,dx=+\infty.
$$

Both endpoints are **natural** in Feller's analytic classification
($\Sigma=N=+\infty$). Interior regularity does not imply finiteness of the
accessibility integral. The function $u$ solves $Lu=0$ on $(0,1)$ with
$u(0)=0$ and $u(1)=1$; this statement makes no claim about hitting
probabilities for a stochastic process.

## Depends on

- [Backward generator](../diffusion-generator.md)
- [Standing diffusion regularity](../is-regular-diffusion.md)
- [Scale density](../scale-density.md)
- [Scale function](../scale-function.md)
- [Analytic Dirichlet ratio](../fixation-prob.md)
- [Speed density](../../scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Upper Feller tests for zero drift and variance $x^2(1-x)^2$](upper-feller-tests-for-quartic-variance.md)
- [Lower Feller tests for zero drift and variance $x^2(1-x)^2$](lower-feller-tests-for-quartic-variance.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Integral of a constant on a set](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Lebesgue measure of an open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md)
- [Positive homogeneity of the nonnegative integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)
- [The scale-function ratio solves the Dirichlet problem](../fixation-prob-solves.md)

## Sources

- S. O. Sezer, [*On the Wiener disorder problem*](https://arxiv.org/pdf/1010.4617v1),
  *The Annals of Applied Probability* 20 (2010), electronic reprint, §3,
  (3.2) and §3.1, pp. 8–9, generator after (3.6), (3.8) and the reflection
  before Remark 3.2, with $\mu=1$ and $c=1/2$. Sezer gives the scale
  density and the natural classification at both ends using the iterated
  integrals with $w$, not the single integrals with $m$.
- Mathlib, [interchange of nonnegative integrals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L1105-L1108)
  and [multiplication by a finite nonnegative constant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean#L420-L421).
