# Double pole of cosine divided by the square

Let $g(z)=\cos z/z^2$ for $z\ne0$, where $\cos z=(e^{iz}+e^{-iz})/2$. At zero, $g$ has a pole of order two with principal part $1/z^2$. In its Laurent expansion the regular part consists of even powers:

$$
\frac{\cos z}{z^2}=\frac{1}{z^2}+\sum_{n=0}^{\infty}\frac{(-1)^{n+1}z^{2n}}{(2n+2)!}\qquad(z\ne0).
$$

## Depends on

- [Multiplicity of a pole](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): the order is the pole multiplicity at zero.
- [Principal part with finitely many coefficients](../../../../entire-functions/mittag-leffler-theorem/principal-part.md): the principal part keeps the nonzero negative-power terms of the expansion at zero.

## Proof depends on

- [Laurent-series classification of isolated singularities](../laurent-series-classification-of-isolated-singularities.md)
- [Uniqueness of Laurent coefficients](../../laurent-series/ext-of-tsum-eq.md): the series converges on the punctured unit disc, so its sum there determines its Laurent coefficients at zero.

## Expansion

Attach the cosine Maclaurin series and the finite-principal-part criterion used in chapter 5, “Classification of Singularities,” “Poles,” second worked quotient.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Classification of Singularities,” subsection “Poles”](https://complex-analysis.com/content/classification_of_singularities.html#section2), second worked quotient after Figures 1–3, the cosine expansion and its pole classification.
- For the numerator series, not the quotient or pole order: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Complex.hasSum_cos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L71 "Complex.hasSum_cos").

## Related topics

- [Entire extension of the cosine deficit quotient](entire-extension-of-the-cosine-deficit-quotient.md): the regular extension associated with the complementary numerator.
