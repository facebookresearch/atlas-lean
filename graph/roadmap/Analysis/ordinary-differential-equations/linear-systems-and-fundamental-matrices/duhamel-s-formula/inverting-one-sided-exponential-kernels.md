# Recovering the input of a one-sided exponential integral

Put $h(x)=e^{-|x|}$ on $\mathbb R$. The following two equations for a bounded measurable input $u$ have different, unique answers up to equality almost everywhere:

| Prescribed output at every real $x$ | Input at almost every $s$ |
| --- | --- |
| $\int_1^\infty e^{-y}u(x-y)\,dy=h(x)$ | $u(s)=2e^{s+2}$ for $s<-1$, and $u(s)=0$ for $s>-1$ |
| $\int_x^\infty e^{-2(y-x)}u(y)\,dy=h(x)$ | $u(s)=e^{s}$ for $s<0$, and $u(s)=3e^{-s}$ for $s>0$ |

The first integral samples the past with a delay of one; the second samples the future. The value assigned at the input jump has no effect on either equation.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): boundedness here means essential boundedness for Lebesgue measure; changing a representative on a null set does not change the answer.

## Proof depends on

- [Convolution of an integrable kernel with a bounded signal](../../../harmonic-analysis/fourier-transform/convolution-of-an-integrable-kernel-with-a-bounded-signal.md): both integrals are defined for every $x$ and uniformly bounded by the input bound times the kernel mass (respectively $e^{-1}$ and $1/2$). In the second integral use the convolution variable $x-y\le0$.
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): write the actual first output as $H(x)=e^{-x}\int_{-\infty}^{x-1}e^s u(s)\,ds$. Its integrating-factor primitive is locally absolutely continuous, with derivative $e^{x-1}u(x-1)$ almost everywhere. Hence $H^{\prime}+H=e^{-1}u(x-1)$. Likewise the future output is $K(x)=e^{2x}\int_x^\infty e^{-2s}u(s)\,ds$, so $2K-K^{\prime}=u$. Indeed, a difference quotient of either integrating-factor primitive is a signed average of its locally integrable integrand over a shrinking interval abutting the variable endpoint. The differentiation theorem gives the integrand there almost everywhere (for complex inputs take real and imaginary parts). For the prescribed $h$, the forced inputs are therefore $e(h+h^{\prime})(s+1)$ and $(2h-h^{\prime})(s)$, respectively. Since $h^{\prime}=h$ on the negative half-line and $h^{\prime}=-h$ on the positive one, this gives precisely the table and proves uniqueness.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): to verify existence, integrate the derivative of $e^x h(x)$ from $-\infty$ and that of $e^{-2x}h(x)$ back from $+\infty$. Both limiting endpoint terms vanish. Split at zero when necessary; the two internal endpoint terms cancel by continuity of $h$. Substitution of the forced inputs gives exactly $H=h$ and $K=h$ everywhere, including $x=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The two input recoveries are posed as an exercise in the Problems to §5.3, Problem 10(f)–(g), printed p. 208. The first-order integrating-factor formulas and the bounded-input uniqueness proof give the explicit solutions here.
