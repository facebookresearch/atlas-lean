# Superreplication duality for a generalized uncertain volatility model

In the [quasi-sure framework for uncertain volatility](quasi-sure-framework-for-uncertain-volatility.md), let $\underline\mu, \mu$ be measures on $[0, T]$ with $d\underline\mu \le d\mu$ and $\mu$ Hölder continuous, that is, $\mu_t - \mu_s \le C(t - s)^\alpha$ for some $C, \alpha > 0$ and all $s \le t$, and let $\mathcal P$ be the set of all martingale measures satisfying $H(\underline\mu, \mu)$. Let $f$ be a bounded continuous function on $\Omega$ of one of the forms

- $f = F(B_{t_1}, \dots, B_{t_d})$ with $F$ bounded and continuous;
- $f = G\big(\int_0^T F(B_s)\,ds\big)$ with $F$ continuous and $G$ bounded and continuous;
- $f = G(\sup_{t \le T} B_t)$ with $G$ bounded and continuous.

Then $\Lambda(f) = \sup_{P \in \mathcal P} E_P[f]$.

## Depends on

- [Quasi-sure framework for uncertain volatility](quasi-sure-framework-for-uncertain-volatility.md)
- [Quasi-sure superreplication price](quasi-sure-superreplication-price.md)

## Proof depends on

- [The superreplication price dominates prices under martingale measures](superreplication-price-dominates-martingale-prices.md)

## Proof route

The inequality $\ge$ is the domination by martingale prices. For $\le$, the sublinear functional $\Lambda$ on bounded continuous functions is transferred to the Stone–Čech compactification of the path space, where the Hahn–Banach theorem writes it as a supremum of probability measures $Q$ dominated by it. Each such $Q$ makes the extended coordinate process a martingale with a continuous modification whose quadratic variation satisfies the same bounds, using moment bounds $\Lambda((B_t - B_s)^{2n}) \le C_{2n}\mu([s, t])^n$ and the Hölder continuity of $\mu$; its law $Q^*$ on $\Omega$ lies in $\mathcal P$. For the three classes of payoffs, $E_Q[\tilde f] = E_{Q^*}[f]$, which gives $\Lambda(f) \le \sup_{P \in \mathcal P} E_P[f]$. The unbounded path space is handled by truncation.

## Sources

- L. Denis and C. Martini, "A theoretical framework for the pricing of contingent claims in the presence of model uncertainty", *The Annals of Applied Probability* 16(2):827–852, 2006, <https://doi.org/10.1214/105051606000000169>, read from the Institute of Mathematical Statistics electronic reprint arXiv:math/0607111v1, which differs from the original only in pagination and typographic detail: Section 3, Theorem 3.1; Sections 4–5, the compactification argument, Propositions 4.4, 4.7 and 4.8 and Lemmas 5.4–5.6; Section 6, Theorem 6.1, here stated for the three classes of payoffs that Lemmas 5.4–5.6 place in the class $\Gamma$ of the source.
