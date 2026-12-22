# Rational Laurent expansion outside the unit circle

On the exterior annulus $1<|z|<\infty$, the rational function $f(z)=1/[z(1+z^2)]$ has the Laurent expansion about zero

$$
f(z)=\sum_{n=0}^{\infty}\frac{(-1)^n}{z^{2n+3}}.
$$

This series has only negative powers, beginning with $z^{-3}-z^{-5}+z^{-7}$. Its convergence is asserted for complex $z$ strictly outside the unit circle.

## Depends on

- [Unit circle in the plane](../../../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md): the stated annulus lies strictly outside this circle, identified in the complex plane by $|z|=1$.

## Proof depends on

- [Tail of a geometric series](../../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): with tail index zero and ratio $-1/z^2$, sum the geometric factor after extracting $1/z^3$.
- [Laurent coefficients from a log-modulus fibre](../../../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md): on a circle $|z|=\rho>1$ the geometric series converges absolutely; the one-variable coefficient formula identifies its coefficients uniquely from its sum there.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Laurent Series”](https://complex-analysis.com/content/laurent_series.html#laurent-series), Example 2, second expansion, obtained on the annulus $1<|z|<\infty$ before the exercise.

## Related topics

- [Rational Laurent expansion inside the unit circle](rational-laurent-expansion-inside-the-unit-circle.md): the corresponding expansion for the punctured unit disc.
