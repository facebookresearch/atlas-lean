# The indifference value lies between arbitrage-free bounds

For the [exponential utility indifference value process](exponential-utility-indifference-value-process.md), for every $t \in [0, T]$ and $\alpha \in (0, \infty)$:

1. $C_t(G_{t,T}(\vartheta); \alpha) = 0$ and $C_t(B + G_{t,T}(\vartheta); \alpha) = C_t(B; \alpha)$ for every $\vartheta \in \Theta$;
2.

    $$\operatorname{ess\,inf}_{Q \in \mathcal P^{e,f}} E_Q[B \mid \mathcal F_t] \le C_t(B; \alpha) \le \operatorname{ess\,sup}_{Q \in \mathcal P^{e,f}} E_Q[B \mid \mathcal F_t]$$

    almost surely.

## Depends on

- [Exponential utility indifference value process](exponential-utility-indifference-value-process.md)

## Proof depends on

- [Entropic dual representation of the indifference value](entropic-dual-representation-of-the-indifference-value.md)

## Proof

Write $m_t = E_{Q^E}[\log Z^E_{t,T} \mid \mathcal F_t]$. Since the second supremum in the dual representation is attained at $Q^E$, that representation reads

$$C_t(B; \alpha) = \operatorname*{ess\,sup}_{Q \in \mathcal P^{e,f}}\Big(E_Q[B \mid \mathcal F_t] - \frac1\alpha\big(E_Q[\log Z^Q_{t,T} \mid \mathcal F_t] - m_t\big)\Big).$$

1. For $\vartheta \in \Theta$, $E_Q[G_{t,T}(\vartheta) \mid \mathcal F_t] = 0$ for every $Q \in \mathcal P^{e,f}$, so adding $G_{t,T}(\vartheta)$ to $B$ does not change any term, and $C_t(0; \alpha) = 0$.
2. By the attainment at $Q^E$, $E_Q[\log Z^Q_{t,T} \mid \mathcal F_t] - m_t \ge 0$ for every $Q \in \mathcal P^{e,f}$, with equality for $Q = Q^E$. The first fact bounds each term by $E_Q[B \mid \mathcal F_t]$, which gives the upper bound; the term for $Q = Q^E$ equals $E_{Q^E}[B \mid \mathcal F_t]$, which gives $C_t(B; \alpha) \ge E_{Q^E}[B \mid \mathcal F_t]$ and hence the lower bound.

## Sources

- M. Mania and M. Schweizer, "Dynamic exponential utility indifference valuation", *The Annals of Applied Probability* 15(3):2113–2143, 2005, <https://doi.org/10.1214/105051605000000395>, read from the IMS electronic reprint arXiv:math/0508489v1, which differs from the original only in pagination and typographic detail: Section 2, Lemma 6 and its proof.
