# The Dirichlet kernel formula for constant data on a half-line

Let $k>0$ and let $G_D$ be the [reflected heat kernel](reflected-heat-kernels-on-the-positive-half-line.md) for the endpoint condition $0$. For all $x>0$ and $s>0$,

$$
\int_0^\infty G_D(x,y,s)\,dy=\frac2{\sqrt\pi}\int_0^{x/\sqrt{4ks}}e^{-z^2}\,dz,\qquad
k\int_0^s\partial_yG_D(x,0,r)\,dr=\frac2{\sqrt\pi}\int_{x/\sqrt{4ks}}^\infty e^{-z^2}\,dz .
$$

So the two terms have the sum $1$:

$$
\int_0^\infty G_D(x,y,s)\,dy+k\int_0^s\partial_yG_D(x,0,r)\,dr=1 .
$$

## Depends on

- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [First spatial derivative of the heat kernel](../../one-dimensional-heat-kernel-derivatives-and-domi/heat-kernel-dx.md)
- [Gaussian integral](../../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md), for the sum and for the integrable tail in the limit at the time $0$

## Expansion

Compare the two terms with the solutions for constant data in the text cited below.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=119), University of Toronto APM346, snapshot of 7 June 2021, §3.2.2, (3.2.11)–(3.2.15) and Remark 3.2.1(d), pp. 108–109: background, for the reflected kernels and the formulas on the half-line.
- The formulas and their proof are derived here.
