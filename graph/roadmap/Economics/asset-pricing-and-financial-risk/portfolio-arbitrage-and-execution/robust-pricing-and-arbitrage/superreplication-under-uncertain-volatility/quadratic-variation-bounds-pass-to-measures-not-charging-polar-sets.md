# Quadratic variation bounds pass to martingale measures that do not charge polar sets

In the [quasi-sure framework for uncertain volatility](quasi-sure-framework-for-uncertain-volatility.md), suppose $\mathcal P$ satisfies $H(\underline\mu, \mu)$, and let $P' \in \mathcal P_m$ give measure $0$ to every polar set. Then $d\underline\mu_t \le d\langle B\rangle^{P'}_t \le d\mu_t$ $P'$-almost surely.

## Depends on

- [Quasi-sure framework for uncertain volatility](quasi-sure-framework-for-uncertain-volatility.md)

## Proof depends on

- [The quasi-sure stochastic integral](quasi-sure-stochastic-integral.md)

## Proof route

For $s \le t$, Itô's formula under every $P \in \mathcal P$ and the bracket bounds give, quasi surely and with the quasi-sure stochastic integral $J = \int_s^t (B_u - B_s)\,dB_u$,

$$2J + \underline\mu([s, t]) \le (B_t - B_s)^2 \le 2J + \mu([s, t]).$$

Under $P'$ this integral coincides with the $P'$-stochastic integral, so both inequalities hold $P'$-almost surely, and Itô's formula under $P'$ turns them into the bracket bounds.

## Sources

- L. Denis and C. Martini, "A theoretical framework for the pricing of contingent claims in the presence of model uncertainty", *The Annals of Applied Probability* 16(2):827–852, 2006, <https://doi.org/10.1214/105051606000000169>, read from the Institute of Mathematical Statistics electronic reprint arXiv:math/0607111v1, which differs from the original only in pagination and typographic detail: Section 2.2.3, Proposition 2.12 and its proof.
