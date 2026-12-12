# Merton problem with proportional transaction costs

On a complete filtered probability space carrying a Brownian motion $W$, a bond has constant value $1$ and a stock has price $S_t = S_0\exp((\mu - \sigma^2/2)t + \sigma W_t)$ with $S_0, \sigma > 0$ and $\mu \in \mathbb R$. Purchases cost a fraction $\bar\lambda \in [0, \infty)$ and sales a fraction $\underline\lambda \in [0, 1)$ of the amount transacted, not both zero, so the ask and bid prices are $\bar S = (1 + \bar\lambda)S$ and $\underline S = (1 - \underline\lambda)S$. The investor starts with $\eta_B \ge 0$ bonds and $\eta_S \ge 0$ shares.

- $(\varphi, c)$ is *self-financing* for bid and ask prices $(\underline S, \bar S)$ if

    $$\varphi^0 = \varphi^0_0 + \int_0^\cdot \underline S_{t-}\,d\varphi^\downarrow_t - \int_0^\cdot \bar S_{t-}\,d\varphi^\uparrow_t - \int_0^\cdot c_t\,dt;$$

    for a frictionless price $\tilde S$, the same condition with $\underline S = \bar S = \tilde S$ applies.

- The *liquidation value* is

    $$V(\varphi) = \varphi^0 + (\varphi^1)^+\underline S - (\varphi^1)^-\bar S$$

    and in the frictionless market $\varphi^0 + \varphi^1\tilde S$. A self-financing pair is *admissible* if $(\varphi^0_0, \varphi^1_0) = (\eta_B, \eta_S)$ and its value is nonnegative, and *optimal* if it maximizes $E\int_0^\infty e^{-\delta t}\log c_t\,dt$ over admissible pairs, for a fixed $\delta > 0$.

- A semimartingale $\tilde S$ is a *shadow price process* if $\underline S \le \tilde S \le \bar S$ and the maximal expected utility for the frictionless price $\tilde S$ equals that for $S$ with transaction costs.

## Remarks

The source's claims beyond the statement above. - A *trading strategy* is a predictable finite-variation process $\varphi = (\varphi^0, \varphi^1)$ of holdings in bond and stock, with $\varphi^1 = \varphi^\uparrow - \varphi^\downarrow$ for increasing processes not growing at the same time; a *consumption rate* is a nonnegative adapted $c$ with $\int_0^t c_s\,ds < \infty$.

## Sources

- J. Kallsen and J. Muhle-Karbe, "On using shadow prices in portfolio optimization with transaction costs", *The Annals of Applied Probability* 20(4):1341–1358, 2010, <https://doi.org/10.1214/09-AAP648>, read from the IMS electronic reprint arXiv:1010.4989v1, which differs from the original only in pagination and typographic detail: Section 2, (2.1)–(2.5) and Definitions 2.1 and 2.3, with Remark 2.2 for the frictionless case; Section 3, Definition 3.1.
