# Implied volatility from small call prices

Let $(k, V)$ be a path in Case $(-)$ of [regimes of small option prices](regimes-of-small-option-prices.md), and write $L = L_-$. Then, as
$\theta \to \infty$,

$$
\Bigl|G_-\Bigl(k, L - \frac{\log L}{2}\Bigr) - V\Bigr| = O\Bigl(\frac{1}{L^{1/2}}\Bigr)
\qquad\text{and}\qquad
\Bigl|G_-\Bigl(k, L - \log\frac{\sqrt{4\pi L}}{1 - (1 + k/L)^{-1/2}}\Bigr) - V\Bigr| = O\Bigl(\frac{\log L}{L^{3/2}}\Bigr).
$$

## Depends on

- [Regimes of small option prices](regimes-of-small-option-prices.md)

## Proof depends on

None in ATLAS. The source proves Corollary 6.1 in its Appendix from its Proposition 5.6 and Lemmas 3.1, 4.1, 5.2, 5.8 and A.6, all proved within the source by real analysis on the explicit Black–Scholes functions.

## Sources

- K. Gao and R. Lee, "Asymptotics of implied volatility to arbitrary order", *Finance and Stochastics* 18(2):349–392, 2014, <https://doi.org/10.1007/s00780-013-0223-6>, Corollary 6.1, (6.1) and (6.2), proved in its Appendix from the full asymptotic theorem (Proposition 5.6); the corollary requires only the standing assumptions of Sections 3 and 4, as Section 6 states. Formulas compared on the typeset page.
