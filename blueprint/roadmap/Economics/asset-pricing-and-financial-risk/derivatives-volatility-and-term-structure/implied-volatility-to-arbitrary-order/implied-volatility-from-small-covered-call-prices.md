# Implied volatility from small covered-call prices

Let $(k, V)$ be a path in Case $(+)$ of [regimes of small option prices](regimes-of-small-option-prices.md), write $L = L_+$, and put
$\Lambda_1 = L - \frac{\log L}{2} - \frac{\log\pi}{2}$ and $\Lambda_2 = \Lambda_1 + \frac{\log L}{4L}$. Then, as $\theta \to \infty$,
with $k \wedge L = \min(k, L)$,

$$
\bigl|G_+^2(k, \Lambda_1) - V^2\bigr| = O\Bigl(\Bigl(1 + \frac{k^{1/2}}{L^{1/2}}\Bigr)\Bigl(\frac{\log L}{L} + \frac{k \wedge L}{L}\Bigr)\Bigr),
\qquad
\bigl|G_+^2(k, \Lambda_2) - V^2\bigr| = O\Bigl(\Bigl(1 + \frac{k^{1/2}}{L^{1/2}}\Bigr)\Bigl(\frac1L + \frac{k \wedge L}{L}\Bigr)\Bigr),
$$

$$
\bigl|G_+(k, \Lambda_1) - V\bigr| = O\Bigl(\frac{\log L}{L^{3/2}} + \frac{k \wedge L}{L^{3/2}}\Bigr),
\qquad
\bigl|G_+(k, \Lambda_2) - V\bigr| = O\Bigl(\frac{1}{L^{3/2}} + \frac{k \wedge L}{L^{3/2}}\Bigr).
$$

## Depends on

- [Regimes of small option prices](regimes-of-small-option-prices.md)

## Proof depends on

None in ATLAS. The source proves Corollary 6.3 in its Appendix from its Proposition 5.6 and Lemma A.6, proved within the source by real analysis on the explicit Black–Scholes functions.

## Sources

- K. Gao and R. Lee, "Asymptotics of implied volatility to arbitrary order", *Finance and Stochastics* 18(2):349–392, 2014, <https://doi.org/10.1007/s00780-013-0223-6>, Corollary 6.3, (6.3)–(6.6), proved in its Appendix from Proposition 5.6. Formulas compared on the typeset page.
