# Reflected heat convolution of initial data on a half-line

Let $k>0$, and let $g:[0,\infty)\to\mathbb R$ be continuous such that for every $\varepsilon>0$ there is $A_\varepsilon$ with $|g(y)|\le A_\varepsilon e^{\varepsilon y^2}$ for all $y\ge0$. With the [reflected heat kernels](reflected-heat-kernels-on-the-positive-half-line.md) $G_D,G_N$ put, for $x\ge0$ and $s>0$,

$$
U_D(x,s)=\int_0^\infty G_D(x,y,s)\,g(y)\,dy,\qquad U_N(x,s)=\int_0^\infty G_N(x,y,s)\,g(y)\,dy .
$$

1. $U_D$ and $U_N$ are smooth on $[0,\infty)\times(0,\infty)$ and satisfy $U_s=k\,U_{xx}$ there.
2. For all $s>0$, $U_D(0,s)=0$ and $\partial_xU_N(0,s)=0$.
3. $U_N$, with the values $g(x)$ at $s=0$, is continuous on $[0,\infty)\times[0,\infty)$. If $g(0)=0$, the same holds for $U_D$.
4. For every $S>0$ and $\varepsilon>0$ there is $C$ such that $|U_D(x,s)|$ and $|U_N(x,s)|$ are at most $Ce^{\varepsilon x^2}$ for all $x\ge0$ and $0<s\le S$.

If $g(0)\ne0$, then $U_D$ has no continuous extension to $(0,0)$.

## Depends on

- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Boundary values and masses of the reflected kernels](boundary-values-and-masses-of-the-reflected-kernels.md), for $U_D(0,s)=0$ and for the interior limit of the mass of $G_D$ in the last claim
- [Invariance of the integral under $z\mapsto a-z$](../../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md), with $a=0$, for the integral over the negative half-line
- [Short-time heat convolution for data of Gaussian growth](../../heat-equation-on-euclidean-space/short-time-heat-convolution-for-gaussian-growth-data.md), for the odd and the even extension of $g$, in item 1
- [Initial trace of heat convolution for data of Gaussian growth](../../heat-equation-on-euclidean-space/initial-trace-for-gaussian-growth-data.md), for item 3
- [Gaussian integral](../../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md), for item 4

## Expansion

Compare the four items with the reflected solutions in the text cited below.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=119), University of Toronto APM346, snapshot of 7 June 2021, §3.2.2, (3.2.11)–(3.2.15) and Remark 3.2.1(d), pp. 108–109: background, for the reflected kernels and the formulas on the half-line.
- The statement in this form and its proof are derived here.
