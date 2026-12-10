# The superreplication price dominates prices under martingale measures

In the [quasi-sure framework for uncertain volatility](quasi-sure-framework-for-uncertain-volatility.md), let $\mathcal P'$ be the set of martingale measures that give measure $0$ to every polar set. If $f \in \mathbb L$ is quasi surely nonnegative and $\Lambda(f) < \infty$, then $f \in L^1(P)$ for every $P \in \mathcal P'$ and

$$\Lambda(f) \ge \sup_{P \in \mathcal P'} E_P[f] \ge \sup_{P \in \mathcal P} E_P[f].$$

## Depends on

- [Quasi-sure framework for uncertain volatility](quasi-sure-framework-for-uncertain-volatility.md)
- [Quasi-sure superreplication price](quasi-sure-superreplication-price.md)

## Proof depends on

- [The quasi-sure stochastic integral](quasi-sure-stochastic-integral.md)

## Proof route

If $a + I_T(h) \ge f \ge 0$ quasi surely, the stochastic integral process is bounded below by $-a$ quasi surely, and under each $P \in \mathcal P'$ it is a local martingale bounded below, hence a supermartingale by Fatou's lemma, so $E_P[I_T(h)] \le 0$ and $a \ge E_P[f]$. Every $P \in \mathcal P$ gives measure $0$ to polar sets, which gives the second inequality.

## Sources

- L. Denis and C. Martini, "A theoretical framework for the pricing of contingent claims in the presence of model uncertainty", *The Annals of Applied Probability* 16(2):827–852, 2006, <https://doi.org/10.1214/105051606000000169>, read from the Institute of Mathematical Statistics electronic reprint arXiv:math/0607111v1, which differs from the original only in pagination and typographic detail: Section 2.3.2, Lemma 2.11 and Lemma 2.15 with its proof.
