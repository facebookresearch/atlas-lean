# Laurent expansion of the hyperbolic sine quotient

For $z\in\mathbb C\setminus\{0\}$ let $h(z)=\sinh(z)/z^4$, where $\sinh(z)=(e^z-e^{-z})/2$. The Laurent series of $h$ about zero converges for every $0<|z|<\infty$ and is

$$
h(z)=\frac{1}{z^3}+\frac{1}{3!\,z}+\sum_{n=0}^{\infty}\frac{z^{2n+1}}{(2n+5)!}.
$$

The principal part consists of the terms $z^{-3}$ and $z^{-1}/3!$.

## Depends on

- [Complex hyperbolic sine](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [Principal part with finitely many coefficients](../../../../entire-functions/mittag-leffler-theorem/principal-part.md)

## Proof depends on

- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Laurent expansion on an annulus](../../laurent-expansion.md)
- [Uniqueness of Laurent coefficients](../../laurent-series/ext-of-tsum-eq.md)

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, version released in 2024, ISBN 978-0-6485736-0-9, chapter 5, [Classification of Singularities, Poles](https://complex-analysis.com/content/classification_of_singularities.html#section2), third worked quotient after Figures 1–3, [fixed text of the expansion and its domain](https://github.com/complex-analysis/complex-analysis.github.io/blob/a0d6e6303888eaff025667351bb0a4e4c6579579/content/classification_of_singularities.html#L215-L221), checked 18 December 2026.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §3.4, Definition 3.4.6, p. 50, and §8.4, Exercises 1(a) and 2(a) with answers, pp. 132–133 (definition, absolute convergence and sum of the numerator series); §8.3, Definition 8.3.1, p. 128 and Corollary 8.3.7, p. 131 (Laurent series and uniqueness).
- Pinned Mathlib: [`Complex.hasSum_sinh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L128-L130 "Complex.hasSum_sinh") for the numerator only.
