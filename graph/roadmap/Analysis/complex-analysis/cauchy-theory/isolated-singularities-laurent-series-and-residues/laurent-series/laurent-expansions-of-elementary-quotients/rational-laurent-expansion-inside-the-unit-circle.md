# Rational Laurent expansion inside the unit circle

In the punctured disc $0<|z|<1$, the Laurent series about zero for the complex rational function $f(z)=1/[z(1+z^2)]$ is

$$
f(z)=\frac{1}{z}+\sum_{n=0}^{\infty}(-1)^{n+1}z^{2n+1}.
$$

The only negative-power term here is $1/z$; the nonnegative-power part starts with $-z+z^3-z^5$.

## Depends on

- [Open unit disc](../../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): the domain is this disc with zero omitted.
- [Principal part with finitely many coefficients](../../../../entire-functions/mittag-leffler-theorem/principal-part.md): the principal part at zero is finite.

## Proof depends on

- [Tail of a geometric series](../../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): with tail index zero and ratio $-z^2$, the geometric sum is $1/(1+z^2)$.
- [Uniqueness of Laurent coefficients](../ext-of-tsum-eq.md): equality of sums on the punctured unit disc identifies the coefficients.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Laurent Series”](https://complex-analysis.com/content/laurent_series.html#laurent-series), Example 2, first expansion, obtained on the annulus $0<|z|<1$.

## Related topics

- [Rational Laurent expansion outside the unit circle](rational-laurent-expansion-outside-the-unit-circle.md): the corresponding expansion for the exterior annulus.
