# Single-policy concentrability coefficient

The single-policy concentrability coefficient $C^\pi$ of a batch data distribution $\mu$ is the largest ratio $d^\pi(s,a)/\mu(s,a)$ between one policy's normalized discounted occupancy and the data distribution.

**Setting.** A [stochastic](../../../heuristic-search-and-planning/value-iteration/stochastic.md) Markov decision process has a finite state set $S$, a finite action set $A$, real rewards and transition probabilities $P(s,a,s')$; the discount is $\gamma \in [0, 1)$. Fix an initial distribution $\rho$ on $S$, a data distribution $\mu$ on $S \times A$ and a stationary deterministic policy $\pi : S \to A$. Let $d^\pi(s,a)$ be the [normalized discounted state-action occupancy](../stochastic-policies-and-discounted-occupancy/occupancy.md) of $\pi$, viewed as a row-stochastic policy, from $\rho$:

$$
d^\pi(s,a)=(1-\gamma)\sum_{t=0}^{\infty}\gamma^{t}\,\Pr\big(s_t=s,\ a_t=a\big)
$$

for the chain started from $s_0 \sim \rho$ and following $\pi$.

**Definition.** The single-policy concentrability coefficient is

$$
C^\pi=\max_{(s,a)\in S\times A}\frac{d^\pi(s,a)}{\mu(s,a)}\in[0,+\infty],
$$

where a ratio with $\mu(s,a)=0$ is $0$ when $d^\pi(s,a)=0$ and $+\infty$ otherwise; the source leaves pairs with $\mu(s,a)=0$ open, so these conventions are this definition's. Equivalently, $C^\pi$ is the smallest $C \in [0, +\infty]$ with $d^\pi(s,a)/\mu(s,a)\le C$ for all $s \in S$ and $a \in A$.

## Remarks

The source's claims beyond the statement above.

- The source introduces $C^\pi$ as "the smallest constant that satisfies $\frac{d^\pi(s,a)}{\mu(s,a)} \le C^\pi$, $\forall s\in S, a\in A$" (Definition 1), and continues: "For a stationary deterministic optimal policy, $C^\star := C^{\pi^\star}$ is the 'best' concentrability coefficient definition which is often much smaller than the widely-used uniform concentrability coefficient $C := \max_\pi C^\pi$ which takes the maximum over all policies $\pi$. A small $C^\pi$ implies that data distribution covers $(s, a)$ pairs visited by policy $\pi$, whereas a small $C$ requires the coverage of $(s, a)$ visited by all policies" (§2.3).
- "The case with $C^\star = 1$ recovers the setting with expert data" (§1). For every stationary deterministic $\pi$, [$C^\pi = 1$ exactly when $\mu = d^\pi$](single-policy-concentrability-eq-one-iff.md); [a finite $C$ bounds $C^\pi$ exactly when $d^\pi \le C\mu$ pointwise](single-policy-concentrability-le-iff.md); and [$C^\pi$ is finite exactly when every pair with $\mu(s,a)=0$ has $d^\pi(s,a)=0$](single-policy-concentrability-lt-top-iff.md).
- At the normalized discounted occupancy of a deterministic policy from a fixed initial state, the coefficient $C^\pi$ bounds the Bellman-consistent distribution-shift coefficient: [single-policy concentrability bounds the Bellman-consistent coefficient at the occupancy](bellman-consistent-distribution-shift-oc.md).

## Related topics

- [Concentrability coefficient over admissible distributions](concentrability-over-admissible-distributions.md)
- [Bellman-consistent distribution-shift coefficient](bellman-consistent-distribution-shift.md)

## Sources

- P. Rashidinejad, B. Zhu, C. Ma, J. Jiao and S. Russell, *Bridging Offline Reinforcement Learning and Imitation Learning: A Tale of Pessimism*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), pp. 11702–11716. [Proceedings copy](https://proceedings.neurips.cc/paper/2021/file/60ce36723c17bbac504f2ef4c8a46995-Paper.pdf), §2.1–§2.3, Definition 1 and the discussion after it; also [arXiv:2103.12021v2](https://arxiv.org/abs/2103.12021v2), Definition 1 and Appendix C.6 (the case $C^\star=1$).
