# Producers with identical customers have identical macro influence

Consider a [nested-CES economy in standard form](nested-ces-economy-in-standard-form.md) with a single factor, and two producers $i, j$ that every producer buys from in the same proportion: $\Omega_{ki} = \Omega_{kj}$ for every $k$.

**Theorem.** At the steady state,

$$\frac{\partial \log Y}{\partial \log A_i} = \frac{\partial \log Y}{\partial \log A_j}.$$

## Remarks

Proposition 8 of the source also states $\frac{d^2 \log Y}{d \log A_i^2} = \frac{d^2 \log Y}{d \log A_j^2}$ and, for all $l$, $\frac{d^2 \log Y}{d \log A_l\, d \log A_i} = \frac{d^2 \log Y}{d \log A_l\, d \log A_j}$ (Baqaee–Farhi, NBER Working Paper 23145, revised September 2018, Section 4.1, Proposition 8). The statement above is its first-order part.

## Depends on

- [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md)

## Proof depends on

- [Hulten's theorem](hulten-s-theorem.md)

## Proof sketch

A proof must show that the columns $\Psi_{(i)}$ and $\Psi_{(j)}$ of the Leontief inverse differ only by $e_i - e_j$, so that $\lambda_i = \Psi_{0i} = \Psi_{0j} = \lambda_j$, and apply [Hulten's theorem](hulten-s-theorem.md).

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4.1, Proposition 8 (macro-influence) and footnote 34. Locators are to NBER Working Paper 23145, revised September 2018, p. 29.
