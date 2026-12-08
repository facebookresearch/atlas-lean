# The inference from winning is U-shaped

In a [Poisson common-value first-price auction](poisson-common-value-first-price-auctions.md), the expected value conditional on the highest rival signal being at most $s$,

$$
\mathbb E[v \mid s_{(1)} \le s] = \frac{\rho e^{-\eta(1 - F_h(s))} v_h + (1 - \rho) e^{-\eta(1 - F_\ell(s))} v_\ell}{\rho e^{-\eta(1 - F_h(s))} + (1 - \rho) e^{-\eta(1 - F_\ell(s))}},
$$

is strictly decreasing for $s < \breve s$, strictly increasing for $s > \breve s$, and has its unique minimum at the neutral signal $\breve s$.

## Proof sketch

The conditional expectation is increasing in the likelihood ratio $e^{-\eta(1 - F_h(s))} / e^{-\eta(1 - F_\ell(s))}$, whose derivative is $\eta\, e^{\eta(F_h(s) - F_\ell(s))} (f_h(s) - f_\ell(s))$, negative below $\breve s$ and positive above.

## Depends on

- [Poisson common-value first-price auctions](poisson-common-value-first-price-auctions.md)

## Proof depends on

None.

## Sources

- Stephan Lauermann and Andre Speit, "Bidding in Common-Value Auctions With an Unknown Number of Competitors", Econometrica 91(2) (2023), 493–527, doi:10.3982/ECTA17793, Section 3.2, equation (3) and Lemma 2 with its proof (p. 497).
