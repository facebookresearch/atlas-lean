# Complete Radner and Arrow–Debreu equilibria

On a complete filtered probability space $(\Omega, \mathcal F_1, (\mathcal F_t)_{t \in [0, 1]}, P)$, an economy has $M$ agents and one consumption good. Consumption plans are optional nondecreasing processes $C$ in a set $\mathcal C$; agent $m$ has a utility functional $\mathcal U_m : \mathcal C \to \mathbb R \cup \{\pm\infty\}$ and a cumulative income $I^m \in \mathcal C$. A numéraire pays $\Psi > 0$ at $t = 1$, and $J$ stocks pay dividend rates $\theta = (\theta^j)$ and terminal dividends $\Theta = (\Theta^j)$.

- A *$(B, S)$-market* is an optional process $B > 0$ with $B_1 = \Psi$ and a $J$-dimensional semimartingale $S$ with $S^j_1 = \Theta^j/B_1 + \int_0^1 \theta^j_u/B_u\,du$. A probability $Q \sim P$ under which $S$ is a martingale is an *equivalent martingale measure*, and the market is *complete* if there is exactly one.
- A pair of a $(B, S)$-market and consumptions $\hat C^m \in \mathcal C$ is a *complete Radner equilibrium* if the market is complete with equivalent martingale measure $Q$; the clearing condition $\sum_m \hat C^m_t = \sum_m I^m_t$ holds for $t \in [0, 1]$; and for each $m$, $|\mathcal U_m(\hat C^m)| + E_Q[\int_0^1 dI^m_t/B_t] < \infty$, $E_Q[\int_0^1 d\hat C^m_t/B_t] = E_Q[\int_0^1 dI^m_t/B_t]$, and $\mathcal U_m(\hat C^m) \ge \mathcal U_m(C)$ for every $C \in \mathcal C$ with $E_Q[\int_0^1 dC_t/B_t] = E_Q[\int_0^1 dI^m_t/B_t]$.
- A pair of an optional process $\mathcal P > 0$ and consumptions $\hat C^m \in \mathcal C$ is an *Arrow–Debreu equilibrium* if the clearing condition holds and for each $m$, $|\mathcal U_m(\hat C^m)| + E[\int_0^1 \mathcal P_t\,dI^m_t] < \infty$,

    $$E[\int_0^1 \mathcal P_t\,d\hat C^m_t] = E[\int_0^1 \mathcal P_t\,dI^m_t]$$

    and $\mathcal U_m(\hat C^m) \ge \mathcal U_m(C)$ for every $C \in \mathcal C$ with $E[\int_0^1 \mathcal P_t\,dC_t] = E[\int_0^1 \mathcal P_t\,dI^m_t]$.

## Sources

- D. Kramkov, "Existence of an endogenously complete equilibrium driven by a diffusion", *Finance and Stochastics* 19(1):1–22, 2015, <https://doi.org/10.1007/s00780-014-0250-y>, read from arXiv:1304.3516v2, whose arXiv comment states that it was made identical to the version accepted by the journal: Section 2, (1)–(2), Definitions 2.1 and 2.3.
