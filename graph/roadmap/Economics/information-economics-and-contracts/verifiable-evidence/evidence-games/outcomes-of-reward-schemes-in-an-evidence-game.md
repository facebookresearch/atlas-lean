# Outcomes of reward schemes in an evidence game

Let $T$ be the finite type set and $L(t)$ the available messages of type $t$ in [Evidence game](evidence-game.md). In particular, $t\in L(t)$ and $s\in L(t)$ implies $L(s)\subseteq L(t)$. A reward scheme $\rho:T\to\mathbb R$ gives type $t$ the reward $\max_{r\in L(t)}\rho(r)$.

For every $\pi\in\mathbb R^T$, the following conditions are equivalent:

- There is a reward scheme $\rho$ with $\pi_t=\max_{r\in L(t)}\rho(r)$ for all $t\in T$.
- (IC) For all $t,s\in T$ with $s\in L(t)$, one has $\pi_s\le\pi_t$.

## Sources

- S. Hart, I. Kremer and M. Perry, *Evidence Games: Truth and Commitment*, American Economic Review 107(3) (2017), 690–713, [Section III.B, pp. 698–699, and Section III.E, p. 701](https://math.huji.ac.il/~hart/papers/st-ne-aer.pdf), (L1), (L2), reward schemes and the incentive constraints (IC).
