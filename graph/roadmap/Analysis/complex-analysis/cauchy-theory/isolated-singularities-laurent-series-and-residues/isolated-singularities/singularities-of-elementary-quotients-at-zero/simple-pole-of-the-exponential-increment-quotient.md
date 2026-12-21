# Simple pole of the exponential increment quotient

The function $z\mapsto(e^z-1)/z^2$ on $\mathbb C\setminus\{0\}$ has a simple pole at zero. Its Laurent expansion there is

$$
\frac{e^z-1}{z^2}=\frac{1}{z}+\sum_{n=0}^{\infty}\frac{z^n}{(n+2)!}\qquad(z\ne0).
$$

Its principal part, the sum of the negative-power terms, is $1/z$.

## Depends on

- [Multiplicity of a pole](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): the order is the pole multiplicity at zero.
- [Principal part with finitely many coefficients](../../../../entire-functions/mittag-leffler-theorem/principal-part.md): the principal part keeps the nonzero negative-power terms of the expansion at zero.

## Proof depends on

- [Laurent-series classification of isolated singularities](../laurent-series-classification-of-isolated-singularities.md)
- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): subtract the constant term of the exponential series before dividing by the square.
- [Uniqueness of Laurent coefficients](../../laurent-series/ext-of-tsum-eq.md): the series converges on the punctured unit disc, so its sum there determines its Laurent coefficients at zero.

## Expansion

Attach the pole-order criterion for a finite Laurent principal part used in chapter 5, “Classification of Singularities,” “Poles,” first worked quotient.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Classification of Singularities,” subsection “Poles”](https://complex-analysis.com/content/classification_of_singularities.html#section2), first worked quotient after Figures 1–3, the expansion and its pole classification.
