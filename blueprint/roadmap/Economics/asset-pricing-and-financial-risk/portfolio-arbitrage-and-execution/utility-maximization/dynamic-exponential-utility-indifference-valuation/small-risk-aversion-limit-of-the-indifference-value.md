# Small risk aversion limit of the indifference value

For the [exponential utility indifference value process](exponential-utility-indifference-value-process.md), for every $t \in [0, T]$ and $\alpha \in (0, \infty)$, almost surely

$$E_{Q^E}[B \mid \mathcal F_t] \le C_t(B; \alpha) \le E_{Q^E}[B \mid \mathcal F_t] + \frac\alpha2\|B\|^2_\infty e^{\alpha\|B\|_\infty}.$$

In particular $C_t(B; \alpha) \to E_{Q^E}[B \mid \mathcal F_t]$ as $\alpha \to 0$, at rate $\alpha$.

## Depends on

- [Exponential utility indifference value process](exponential-utility-indifference-value-process.md)

## Proof depends on

- [Entropic dual representation of the indifference value](entropic-dual-representation-of-the-indifference-value.md)
- [The indifference value lies between arbitrage-free bounds](indifference-value-lies-between-arbitrage-free-bounds.md)

## Proof

The lower bound was obtained in the proof of the arbitrage-free bounds. For the upper bound, fix $Q \in \mathcal P^{e,f}$ and let $D_{t,T} = Z^Q_{t,T}/Z^E_{t,T}$, the conditional density of $Q$ with respect to $Q^E$. Since $\log Z^E_{t,T} = \log c_E + G_T(\vartheta^E) - \log Z^E_t$ and $G(\vartheta^E)$ is a martingale under both $Q$ and $Q^E$, we have

$$E_Q[\log Z^E_{t,T} \mid \mathcal F_t] = E_{Q^E}[\log Z^E_{t,T} \mid \mathcal F_t]$$

so the term for $Q$ in the dual representation is

$$E_Q[B \mid \mathcal F_t] - \frac1\alpha E_Q[\log D_{t,T} \mid \mathcal F_t].$$

By Bayes' rule $E_Q[B \mid \mathcal F_t] = E_{Q^E}[BD_{t,T} \mid \mathcal F_t]$, and the inequality $\alpha bz \le e^{\alpha b} + z\log z - z$ for $z \ge 0$ together with $E_{Q^E}[D_{t,T} \mid \mathcal F_t] = 1$ and

$$E_{Q^E}[D_{t,T}\log D_{t,T} \mid \mathcal F_t] = E_Q[\log D_{t,T} \mid \mathcal F_t]$$

gives

$$E_Q[B \mid \mathcal F_t] \le \frac1\alpha\big(E_{Q^E}[e^{\alpha B} \mid \mathcal F_t] - 1\big) + \frac1\alpha E_Q[\log D_{t,T} \mid \mathcal F_t].$$

Hence every term is at most $\frac1\alpha(E_{Q^E}[e^{\alpha B} \mid \mathcal F_t] - 1)$, and so is $C_t(B; \alpha)$. Finally, for $|b| \le \|B\|_\infty$, Taylor's formula gives

$$\frac{e^{\alpha b} - 1}{\alpha} - b \le \frac\alpha2 b^2 e^{\alpha\|B\|_\infty}$$

which yields the stated bound.

## Sources

- M. Mania and M. Schweizer, "Dynamic exponential utility indifference valuation", *The Annals of Applied Probability* 15(3):2113–2143, 2005, <https://doi.org/10.1214/105051605000000395>, read from the IMS electronic reprint arXiv:math/0508489v1, which differs from the original only in pagination and typographic detail: Section 6.1, Theorem 17 and its proof, here stated for each fixed $t$ with an explicit constant.
