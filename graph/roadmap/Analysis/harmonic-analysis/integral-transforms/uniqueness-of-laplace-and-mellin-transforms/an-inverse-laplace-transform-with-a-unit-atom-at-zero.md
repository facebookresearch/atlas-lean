# An inverse Laplace transform with a unit atom at zero

For real $s>0$, consider $F(s)=(s+1)/s$. Its one-sided inverse in Lebl's impulse convention is $\delta_0+1$: a unit point mass at time zero together with the constant density one for positive time. Write $m_+$ for Lebesgue measure restricted to $[0,\infty)$ and $\nu=\delta_0+m_+$. Then

$$
\int_{[0,\infty)} e^{-st}\,d\nu(t)=1+\frac1s.
$$

The atom contributes its full mass because the interval of integration contains zero. In contrast, $F$ has no inverse among ordinary continuous functions of exponential order on $[0,\infty)$: their transforms tend to zero as $s\to+\infty$, whereas $F(s)\to1$.

## Depends on

- [Inverse one-sided Laplace transform on continuous functions](inverse-one-sided-laplace-transform.md): the ordinary inverse takes values in continuous functions, when such a preimage exists.
- [Exponential order at positive infinity](exponential-order-at-positive-infinity.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof sketch

Split the rational expression into $1$ and $1/s$. Testing the point mass against $t\mapsto e^{-st}$ gives its value at zero, namely one. Integrating the same kernel against the constant density gives $1/s$. Adding these two integrals proves the identity; no transform rule for a classical derivative is applied to the impulse.

For an ordinary continuous $f$ of exponential order, enlarge $M$ on an initial compact interval so that $|f(t)|\le M e^{ct}$ holds on the whole half-line. For real $s>c$ its transform is bounded in absolute value by $M\int_0^\infty e^{-(s-c)t}\,dt=M/(s-c)$. Changing the value of $f$ at $t=0$ cannot supply the missing constant: a singleton has Lebesgue measure zero.

## Proof depends on

- [Integral against a scalar point-mass measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md): the unit atom evaluates the bounded exponential kernel on the closed half-line at its endpoint.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound the ordinary transform by the integral of its exponential majorant.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§6.4.2, endpoint convention, printed p. 314](https://www.jirka.org/diffyqs/diffyqs.pdf#page=314) and [Example 6.4.1, p. 315](https://www.jirka.org/diffyqs/diffyqs.pdf#page=315); compare [§6.1.1, Example 6.1.1, p. 294](https://www.jirka.org/diffyqs/diffyqs.pdf#page=294) and [§6.1.2, decay after Theorem 6.1.2, p. 296](https://www.jirka.org/diffyqs/diffyqs.pdf#page=296).
