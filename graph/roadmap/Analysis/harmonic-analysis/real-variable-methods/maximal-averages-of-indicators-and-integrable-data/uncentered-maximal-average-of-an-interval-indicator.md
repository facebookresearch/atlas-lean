# Uncentered maximal average of an interval indicator

Let $a<b$ and $f=\mathbf1_{[a,b]}$ on the real line. Define $M_{\mathrm u}f(x)$ using **all bounded open intervals containing $x$**: take the supremum of $|I|^{-1}\int_I|f(t)|\,dt$ over those intervals $I$. Then

$$
M_{\mathrm u}f(x)=\begin{cases}
(b-a)/(b-x),&x\le a,\\
1,&a<x<b,\\
(b-a)/(x-a),&x\ge b.
\end{cases}
$$

The values on the exterior pieces approach one at the endpoints, and there is no endpoint discontinuity.

## Depends on

- [Measurable scalar indicator function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator-const.md): use its scalar indicator with value one.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): interval length is Lebesgue measure on the line.
- [Least upper bound of a subset](../../../../Order/ordered-sets/supremum.md): the maximal value is a supremum of interval averages.

## Proof depends on

- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the average is the ratio of the overlap length to the length of the averaging interval. Example 2.3(2) gives the exterior formula using the interval spanning the evaluation point and the far endpoint; with open intervals containing the point this is a limiting interval.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=38), Department of Mathematics, Aalto University, 2026, §2.1, Example 2.3(2), printed p. 35, for the uncentered formula and continuity at both endpoints. Remark 2.2(4), pp. 34–35, specifies the open-ball convention; the exterior value is a supremum under that convention.

## Related topics

- [Centered maximal average of an interval indicator](centered-maximal-average-of-an-interval-indicator.md): the same interval indicator with the other convention for averaging.
