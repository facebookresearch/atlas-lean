# Laurent expansion of cosine divided by the square

Let $z\in\mathbb C$ be nonzero and let $\cos z$ be the [complex cosine](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md). The Laurent expansion about zero of $\cos z/z^2$ is

$$
\frac{\cos z}{z^2}=\frac{1}{z^2}+\sum_{n=0}^{\infty}\frac{(-1)^{n+1}z^{2n}}{(2n+2)!}.
$$

The principal part is $1/z^2$.

## Depends on

- [Complex cosine](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md)
- [Laurent expansion on an annulus](../../laurent-expansion.md)
- [Principal part with finitely many coefficients](../../../../entire-functions/mittag-leffler-theorem/principal-part.md)

## Proof depends on

- [Maclaurin series of complex cosine](maclaurin-series-of-complex-cosine.md)
- [Uniqueness of Laurent coefficients](../../laurent-series/ext-of-tsum-eq.md)

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Classification of Singularities,” subsection “Poles”](https://complex-analysis.com/content/classification_of_singularities.html#section2), second worked quotient after Figures 1–3, the cosine expansion and its pole classification.
- For the numerator series, not the quotient or pole order: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Complex.hasSum_cos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L71 "Complex.hasSum_cos").

## Related topics

- [Entire extension of the cosine deficit quotient](entire-extension-of-the-cosine-deficit-quotient.md)
