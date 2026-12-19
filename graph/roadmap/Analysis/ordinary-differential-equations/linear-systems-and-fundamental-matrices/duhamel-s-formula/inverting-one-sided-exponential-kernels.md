# Recovering the input of a one-sided exponential integral

Put $h(x)=e^{-|x|}$ on $\mathbb R$. The following two equations for a real- or complex-valued, Lebesgue measurable input $u$ on $\mathbb R$ that is essentially bounded for Lebesgue measure have different, unique answers up to equality almost everywhere:

| Prescribed output at every real $x$ | Input at almost every $s$ |
| --- | --- |
| $\int_1^\infty e^{-y}u(x-y)\,dy=h(x)$ | $u(s)=2e^{s+2}$ for $s<-1$, and $u(s)=0$ for $s>-1$ |
| $\int_x^\infty e^{-2(y-x)}u(y)\,dy=h(x)$ | $u(s)=e^{s}$ for $s<0$, and $u(s)=3e^{-s}$ for $s>0$ |

The first integral samples the past with a delay of one; the second samples the future. The value assigned at the input jump has no effect on either equation.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Convolution of an integrable kernel with a bounded signal](../../../harmonic-analysis/fourier-transform/convolution-of-an-integrable-kernel-with-a-bounded-signal.md)
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- the rewriting of both outputs by an integrating factor: $e^{-x}\int_{-\infty}^{x-1}e^su(s)\,ds$ and $e^{2x}\int_x^\infty e^{-2y}u(y)\,dy$;
- the vanishing lemma: a locally integrable function whose integral over every bounded interval is zero vanishes almost everywhere;
- the evaluation of both outputs at the two tabulated inputs, case by case in the sign of $x$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §5.3, Problem 10(f)–(g), printed p. 208, for the two integral equations with prescribed output $e^{-|x|}$. The main result is derived here.
