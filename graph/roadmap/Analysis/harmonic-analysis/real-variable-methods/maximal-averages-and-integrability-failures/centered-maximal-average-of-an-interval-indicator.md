# Centered maximal average of an interval indicator

Let $a<b$ be real, and let $f$ equal one on $[a,b]$ and zero elsewhere. Take $Mf(x)$ to be the supremum, over $r>0$, of $(2r)^{-1}\int_{x-r}^{x+r}|f(t)|\,dt$. Then

$$
Mf(x)=\begin{cases}
(b-a)/(2(b-x)),&x\le a,\\
1,&a<x<b,\\
(b-a)/(2(x-a)),&x\ge b.
\end{cases}
$$

At either endpoint the value is $1/2$, so the function jumps there.

## Depends on

- [Measurable scalar indicator function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator-const.md): use its scalar indicator with value one.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): interval length is Lebesgue measure on the line.
- [Least upper bound of a subset](../../../../Order/ordered-sets/supremum.md): the maximal value is a supremum of interval averages.

## Proof depends on

- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the integral over a centered interval is the length of its overlap with $[a,b]$. The exterior radii given in Example 2.3(1) reach the far endpoint; an interval contained in $(a,b)$ gives average one at an interior point.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=38), Department of Mathematics, Aalto University, 2026, §2.1, Example 2.3(1), printed p. 35, for the formula, exterior radii and endpoint jumps.

## Related topics

- [Uncentered maximal average of an interval indicator](uncentered-maximal-average-of-an-interval-indicator.md): the same interval indicator with the other convention for averaging.
