# Frictionless prices within the spread dominate the market with transaction costs

For the [Merton problem with proportional transaction costs](merton-problem-with-proportional-transaction-costs.md), let $\tilde S$ be a continuous semimartingale with $\underline S \le \tilde S \le \bar S$. If $((\psi^0, \psi^1), \kappa)$ is admissible in the market with transaction costs, then with

$$\tilde\psi^0 = \psi^0_0 + \int_0^\cdot \tilde S_t\,d\psi^\downarrow_t - \int_0^\cdot \tilde S_t\,d\psi^\uparrow_t - \int_0^\cdot \kappa_t\,dt,$$

the pair $((\tilde\psi^0, \psi^1), \kappa)$ is admissible in the frictionless market with price $\tilde S$. Consequently, the maximal expected utility for $\tilde S$ is at least that with transaction costs.

## Depends on

- [Merton problem with proportional transaction costs](merton-problem-with-proportional-transaction-costs.md)

## Proof

The pair $((\tilde\psi^0, \psi^1), \kappa)$ is self-financing for $\tilde S$ by construction and starts at $(\eta_B, \eta_S)$. Since $S$ is continuous, $\underline S_{t-} = \underline S_t$ and $\bar S_{t-} = \bar S_t$, so subtracting the self-financing condition with transaction costs gives

$$\tilde\psi^0 - \psi^0 = \int_0^\cdot (\tilde S_t - \underline S_t)\,d\psi^\downarrow_t + \int_0^\cdot (\bar S_t - \tilde S_t)\,d\psi^\uparrow_t \ge 0.$$

Hence

$$\tilde\psi^0 + \psi^1\tilde S \ge \psi^0 + (\psi^1)^+\tilde S - (\psi^1)^-\tilde S \ge \psi^0 + (\psi^1)^+\underline S - (\psi^1)^-\bar S = V(\psi) \ge 0,$$

so the frictionless value is nonnegative and the pair is admissible for $\tilde S$, with the same consumption rate $\kappa$. Taking the supremum of $E\int_0^\infty e^{-\delta t}\log\kappa_t\,dt$ gives the comparison of maximal utilities.

## Sources

- J. Kallsen and J. Muhle-Karbe, "On using shadow prices in portfolio optimization with transaction costs", *The Annals of Applied Probability* 20(4):1341–1358, 2010, <https://doi.org/10.1214/09-AAP648>, read from the IMS electronic reprint arXiv:1010.4989v1, which differs from the original only in pagination and typographic detail: Section 3, the remark after Definition 3.1; Section 4, the first part of the proof of Theorem 4.6.
