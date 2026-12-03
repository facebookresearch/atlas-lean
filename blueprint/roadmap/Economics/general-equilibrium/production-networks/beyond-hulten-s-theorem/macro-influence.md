# Producers with identical customers have identical macro influence

Consider a [nested-CES economy in standard form](nested-ces-economy-in-standard-form.md) with a single factor, and two producers $i, j$ that every producer buys from in the same proportion: $\Omega_{ki} = \Omega_{kj}$ for every $k$.

**Theorem.** At the steady state,

$$\frac{\partial \log Y}{\partial \log A_i} = \frac{\partial \log Y}{\partial \log A_j}, \qquad \frac{\partial^2 \log Y}{\partial (\log A_i)^2} = \frac{\partial^2 \log Y}{\partial (\log A_j)^2},$$

and

$$\partial^2 \log Y/(\partial \log A_l\, \partial \log A_i) = \partial^2 \log Y/(\partial \log A_l\, \partial \log A_j)$$

for every producer $l$.

## Depends on

- [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md)

## Proof depends on

- [Hulten's theorem](hulten-s-theorem.md)
- [Second-order network centrality](second-order-network-centrality.md)

## Proof sketch

A proof must show that the columns $\Psi_{(i)}$ and $\Psi_{(j)}$ of the Leontief inverse agree in every row except rows $i$ and $j$ themselves, and that this suffices: the sales shares agree, $\lambda_i = \Psi_{0i} = \Psi_{0j} = \lambda_j$, and the covariance terms of [second-order network centrality](second-order-network-centrality.md) agree for every $k$, including $k = i$ and $k = j$, whose rows of $\Omega$ need separate treatment. It must also state the source's reason that the result needs a single factor.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4.1, Proposition 8 (macro-influence) and footnote 34. Locators are to NBER Working Paper 23145, revised September 2018, p. 29.
