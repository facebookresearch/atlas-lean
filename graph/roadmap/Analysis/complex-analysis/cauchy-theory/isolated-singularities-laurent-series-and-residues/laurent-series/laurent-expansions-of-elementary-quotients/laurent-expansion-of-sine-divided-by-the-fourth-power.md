# Laurent expansion of sine divided by the fourth power

For every nonzero complex number $z$, the Laurent expansion about zero of the quotient of complex sine, $\sin z=(e^{iz}-e^{-iz})/(2i)$, by $z^4$ is

$$
\frac{\sin z}{z^4}
=\frac{1}{z^3}-\frac{1}{3!\,z}
 +\sum_{n=0}^{\infty}\frac{(-1)^n z^{2n+1}}{(2n+5)!}.
$$

Its principal part (the negative-power terms) is $z^{-3}-1/(3!\,z)$. The remaining power series converges for every $z\in\mathbb C$; the full expansion is valid on $0<|z|<\infty$.

## Depends on

- [Principal part with finitely many coefficients](../../../../entire-functions/mittag-leffler-theorem/principal-part.md): at the center, the negative-power terms form the finite principal part.

## Proof depends on

- [Uniqueness of Laurent coefficients](../ext-of-tsum-eq.md): on the punctured unit disc the identity of sums identifies the Laurent coefficients at zero; the sine expansion supplies the formula on the larger domain.
- [Maclaurin series of the complex sine](../../../../../sequences-and-series/trigonometric-and-harmonic-series/maclaurin-series-of-the-complex-sine.md)
- [Multiplying a sum by a fixed left factor](../../../../../../Topology/infinite-sums/left-multiplication-preserves-sums/multiplying-a-sum-by-a-fixed-left-factor.md)
- [Sum of a series after removing its initial terms](../../../../../../Topology/infinite-sums/sum-of-a-series-after-removing-its-initial-terms.md)

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Laurent Series,” Example 1](https://complex-analysis.com/content/laurent_series.html#laurent-series), for division of the sine series by $z^4$, its two principal terms and the domain of convergence; the displayed sum reindexes its analytic tail.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=15), v1.10, §1.2.1, p. 15, the final display before §1.2.2, defines the complex sine by the two exponentials.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, ed. 1.6, §3.4, Definition 3.4.4, p. 49. (not read; unverified)
- For the Maclaurin input rather than the quotient: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Complex.hasSum_sin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L77 "Complex.hasSum_sin").
