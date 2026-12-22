# Failure of integrable control for an odd logarithmic profile

On $I=(-1/2,1/2)$ let $u(0)=0$ and, for $x\ne0$, let $u(x)=-x/(|x|\log|x|)$. There is no nonnegative measurable $g\in L^1(I)$ for which a null set $N\subset I$ can be removed so that

$$
|u(x)-u(y)|\le |x-y|\,[g(x)+g(y)]\qquad(x,y\in I\setminus N,\ x\ne y).
$$

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Real logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md): reflection preserves null sets, so almost every $0<x<1/2$ and its negative both lie outside $N$. The two values differ by $2/|\log x|$ and their distance is $2x$. Integrate the resulting lower bound on $g(x)+g(-x)$ on the positive half-interval; by reflection its integral equals that of $g$ on all of $I$.
- [Integral affine reciprocal](../../real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-affine-reciprocal.md): after substituting $t=-\log x$, the lower bound has integral $\int_{\log 2}^{\infty}dt/t$, which diverges.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.4, Example 5.42, formula on p. 146 and reflection argument on p. 147](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=149).
