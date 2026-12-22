# Triple pole of hyperbolic sine divided by the fourth power

For complex $z\ne0$, consider $h(z)=\sinh z/z^4$, with $\sinh z=(e^z-e^{-z})/2$. Its pole at zero has order three. The Laurent expansion separates its principal part from the positive powers as follows:

$$
\frac{\sinh z}{z^4}=\frac{1}{z^3}+\frac{1}{3!\,z}+\sum_{n=0}^{\infty}\frac{z^{2n+1}}{(2n+5)!}\qquad(z\ne0).
$$

## Depends on

- [Multiplicity of a pole](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): the order is the pole multiplicity at zero.
- [Principal part with finitely many coefficients](../../../../entire-functions/mittag-leffler-theorem/principal-part.md): the principal part keeps the nonzero negative-power terms of the expansion at zero.

## Proof depends on

- [Laurent-series classification of isolated singularities](../laurent-series-classification-of-isolated-singularities.md)
- [Uniqueness of Laurent coefficients](../../laurent-series/ext-of-tsum-eq.md): the series converges on the punctured unit disc, so its sum there determines its Laurent coefficients at zero.

## Expansion

Attach the hyperbolic sine Maclaurin series and the finite-principal-part criterion used in chapter 5, “Classification of Singularities,” “Poles,” third worked quotient.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Classification of Singularities,” subsection “Poles”](https://complex-analysis.com/content/classification_of_singularities.html#section2), third worked quotient after Figures 1–3, the hyperbolic sine expansion and its pole classification.
- For the numerator series, not the quotient or pole order: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Complex.hasSum_sinh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L128 "Complex.hasSum_sinh").
