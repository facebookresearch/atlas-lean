# Admissible traces have bounded expected discounted mass

For a causal trace admissible for $(\pi, \mu)$, its mean over the current action is at most $1$, and its expected discounted trace mass lies in $[1, 1/(1-\gamma)]$. In particular, the return-based operator is defined.

Let $M$ be a Markov decision process with a finite nonempty set of states $X$, a finite nonempty set of actions $A$ and transition probabilities $P(x' \mid x,a)$ that are nonnegative and sum to $1$ over $x'$, and let $0 \le \gamma < 1$. Let $\pi, \mu$ be stochastic policies and $c$ a causal trace [admissible](is-admissible.md) for $(\pi, \mu)$. Then for every pair $(x,a)$, every $t \ge 1$ and every history $h_t$ of length $t$,

$$\sum_{b \in A} \mu(b \mid x_t)\, c_t(b, h_t) \le 1, \qquad 1 \le C(x,a) \le \frac{1}{1-\gamma}.$$

Here $C(x,a)$ is the expected discounted trace mass of the [return-based off-policy operator](return-based-off-policy-operator.md).

## Depends on

- [Causal trace](causal-trace.md)
- [Return-based off-policy operator](return-based-off-policy-operator.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Admissible causal trace](is-admissible.md)

## Proof depends on

- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Causal trace](causal-trace.md)
- [Return-based off-policy operator](return-based-off-policy-operator.md)
- [Product of a causal trace along a trajectory](trace-prod.md)

## Expansion

**Action mean.** Admissibility bounds the action sum by $\sum_b \pi(b \mid x_t) = 1$. By the product form of the law, $\mathbb{P}(h_t = h, a_t = b) = \mathbb{P}(h_t = h)\, \mu(b \mid x_t)$ for $t \ge 1$, so on every event $\{h_t = h\}$ the trace $c_t$ and the action sum have the same integral.

**Derived finite-time bound.** For every $t \ge 1$,

$$\mathbb{E}^\mu_{x,a}\Bigl[\prod_{s=1}^t c_s\Bigr] \le 1.$$

This intermediate estimate is derived here, not stated in the cited paper. The product $\prod_{s<t} c_s$ is a nonnegative function of $h_t$, so summing over the finitely many histories gives

$$\mathbb{E}\Bigl[\prod_{s \le t} c_s\Bigr] = \sum_h \mathbb{P}(h_t = h) \prod_{s<t} c_s(h) \sum_b \mu(b \mid x_t)\, c_t(b, h) \le \mathbb{E}\Bigl[\prod_{s<t} c_s\Bigr].$$

Induction from the empty product, whose expectation is $1$, proves the estimate. Summing $\gamma^t$ times these bounds gives $C \le \sum_{t \ge 0} \gamma^t = 1/(1-\gamma)$; $C \ge 1$ comes from the $t = 0$ term.

**Source form of the mass bound.** Remark 1 gives $\eta(x,a) = 1-(1-\gamma)C(x,a) \in [0,\gamma]$. Since $1-\gamma > 0$, this is equivalent to the two-sided bound on $C(x,a)$ in the main statement.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 3.1, pp. 4-5 (averaging $c_t$ over $a_t$ given $\mathcal{F}_t$ in the proof of Theorem 1, and $C \ge 1$) and Remark 1 ($\eta(x,a) \in [0,\gamma]$, equivalent to $1 \le C(x,a) \le 1/(1-\gamma)$). The finite-time trace-product bound is the separately derived remark in the Expansion.
