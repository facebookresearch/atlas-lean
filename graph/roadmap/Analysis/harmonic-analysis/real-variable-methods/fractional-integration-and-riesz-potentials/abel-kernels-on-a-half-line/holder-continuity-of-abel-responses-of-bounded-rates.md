# Hölder continuity of Abel responses of bounded rates

Let $0<\beta<1$. For a rate $j$ on $[0,\infty)$, integrable on bounded intervals, write $Y_j(t)=\int_0^t(t-s)^{\beta-1}j(s)\,ds$ for the Abel response at $t\ge0$, wherever the integral converges absolutely. Suppose $j$ is measurable on $[0,\infty)$ and $|j|\le K$ almost everywhere for a constant $K\ge0$. Then $Y_j(t)$ converges absolutely for every $t\ge0$, $Y_j(0)=0$, and for all $t,t'\ge0$

$$
|Y_j(t')-Y_j(t)|\le\frac{2K}{\beta}\,|t'-t|^{\beta} .
$$

In particular $Y_j$ is continuous on $[0,\infty)$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $\int_0^hu^{\beta-1}du=h^\beta/\beta$, with the continuous antiderivative $u^\beta/\beta$.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bounds each part of the difference by $K$ times the integral of the kernel difference.

## Expansion

- Formalize the estimate, derived here.

## Sources

- Derived here.
