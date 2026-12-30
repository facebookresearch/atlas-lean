# Independent continuous functions give independent integral functionals

Let $V=C([0,1],\mathbb R)$ and let $b_1,\ldots,b_m$ be a linearly independent family in $V$, where $m$ is a nonnegative integer. For $1\le j\le m$ define

$$
L_j(f)=\int_0^1 b_j(y)f(y)\,dy \qquad (f\in V)
$$

with respect to length measure. For the interval integral, extend the functions to the real line by keeping their endpoint values outside $[0,1]$.

The maps $L_1,\ldots,L_m$ are linearly independent in the algebraic dual of $V$, the space of real linear maps $V\to\mathbb R$. In other words, if real coefficients $c_1,\ldots,c_m$ satisfy

$$
\sum_{j=1}^m c_j L_j(f)=0 \quad\text{for every } f\in V,
$$

then every $c_j$ is zero. For $m=0$ this is the independence of the empty family.

## Depends on

- [Continuous functions on the unit interval](../kernel-space.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Clamped extension](../kernel-extend.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md), with length measure

## Proof depends on

- [The integral pairing of continuous functions on the unit interval](../integral-pairing-on-the-unit-interval.md), for the linearity of the pairing and the positivity of the square integral
- [Continuity of the clamped extension](../kernel-extend-continuous.md)
- [The clamped extension agrees with the function on $[0, 1]$](../kernel-extend-apply-of-mem.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Interval integral of a finite sum](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/interval-integral-of-a-finite-sum.md)
- [Strict comparison of interval integrals](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/strict-comparison-of-interval-integrals.md)

## Expansion

The linearity of the integral pairing and the positive definiteness of the square integral on $C([0,1],\mathbb R)$ have a page. No further steps need pages.

## Sources

This result is derived here. The interval and extension conventions are those of the linked definitions.
