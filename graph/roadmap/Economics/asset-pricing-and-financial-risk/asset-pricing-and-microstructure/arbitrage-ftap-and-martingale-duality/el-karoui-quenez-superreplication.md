# Superreplication price equals the supremum over martingale measures

In an incomplete Ito market, the smallest initial capital from which self-financing trading dominates a contingent claim at maturity equals the supremum of the expected discounted payoffs over equivalent martingale measures, and an optimal superhedging strategy exists.

**Setting.** Let $W$ be an $n$-dimensional Brownian motion on $[0,T]$ with its augmented filtration, and let $d\le n$ discounted prices satisfy

$$
dS^i_t=S^i_t\sum_{j=1}^n\sigma^{ij}_t\,(\theta^j_t\,dt+dW^j_t),\qquad i=1,\dots,d,
$$

with bounded progressively measurable $\sigma$ and $\theta$, and $\sigma_t\sigma_t^\top$ uniformly positive definite. Then the set $\mathcal{M}^e$ of [equivalent martingale measures](equivalent-martingale-measure.md) is nonempty. Let $B\ge0$ be an $\mathcal{F}_T$-measurable discounted claim with $\sup_{Q\in\mathcal{M}^e}E_Q[B]<\infty$, and define

$$
\pi(B)=\inf\{x\in\mathbb{R}:\ x+(H\cdot S)_T\ge B\ \text{a.s. for some admissible }H\}.
$$

**Theorem (El Karoui and Quenez 1995).** One has

$$
\pi(B)=\sup_{Q\in\mathcal{M}^e}E_Q[B],
$$

the infimum is attained, and the value process $V_t=\operatorname{ess\,sup}_{Q\in\mathcal{M}^e}E_Q[B\mid\mathcal{F}_t]$ admits a version that is the minimal superhedging value process allowing withdrawals.

## Expansion

- Lower bound: for admissible $H$ and $Q\in\mathcal{M}^e$, the gains $H\cdot S$ form a $Q$-supermartingale, so any superhedging capital $x$ satisfies $x\ge E_Q[B]$.
- Dynamic programming: stability of $\mathcal{M}^e$ under pasting shows that $V$ is a $Q$-supermartingale for every $Q\in\mathcal{M}^e$.
- Optional decomposition of $V$ gives $V=V_0+H\cdot S-C$ with $C$ nondecreasing, so $V_0+(H\cdot S)_T\ge V_T=B$ and $V_0$ is attained.

## Depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)
- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Proof depends on

- [Optional decomposition of supermartingales](kramkov-optional-decomposition.md)
- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Sources

- [El Karoui and Quenez, Dynamic programming and pricing of contingent claims in an incomplete market (1995)](https://doi.org/10.1137/s0363012992232579)
