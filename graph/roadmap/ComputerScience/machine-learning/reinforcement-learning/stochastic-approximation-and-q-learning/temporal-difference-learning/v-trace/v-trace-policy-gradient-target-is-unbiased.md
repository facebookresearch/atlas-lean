# The V-trace policy-gradient target is unbiased

Let $M$ be a [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite set of states $X$, a finite set of actions $A$, real rewards $r(x, a)$ and transition probabilities $p(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$, let $\pi$ (the target policy) and $\mu$ (the behaviour policy) be [stochastic policies](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) and let $\bar\rho \ge \bar c \ge 0$ be [real truncation levels](parameters.md). Assume that the [policy $\pi_{\bar\rho}$](policy-evaluated-by-v-trace.md) is given at every state, that is, $\sum_{b \in A} \min\bigl(\bar\rho\mu(b \mid y), \pi(b \mid y)\bigr) > 0$ for every state $y$, and let $V^{\pi_{\bar\rho}}$ and $Q^{\pi_{\bar\rho}}$ be its [value function](../../../stochastic-policies-and-discounted-occupancy/stoch-value.md) and [action value](../../../performance-difference-lemma/stoch-qvalue.md). Let $s \ge 0$ and $n \ge 1$ be integers, and let a [trajectory](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md) start from a state $x_s$ and an action $a_s$ and continue under $\mu$: $x_{t+1} \sim p(\cdot \mid x_t, a_t)$ and $a_{t+1} \sim \mu(\cdot \mid x_{t+1})$ for $t \ge s$, with rewards $r_t = r(x_t, a_t)$. Let $v_{s+1}$ be the [n-step V-trace target](n-step-v-trace-target.md) for $V = V^{\pi_{\bar\rho}}$ at $x_{s+1}$, computed from $(x_t, a_t, r_t)_{t=s+1}^{t=s+1+n}$, and let

$$q_s = r_s + \gamma v_{s+1}.$$

Then for every state $x$ and action $a$, the expectation of $q_s$ given $x_s = x$ and $a_s = a$ is

$$\mathbb{E}[q_s \mid x_s = x, a_s = a] = Q^{\pi_{\bar\rho}}(x, a).$$

## Remarks

*The source.* For the policy-gradient update in the direction (4), Espeholt and coauthors take $q_s \overset{\mathrm{def}}{=} r_s + \gamma v_{s+1}$, an estimate of $Q^{\pi_{\bar\rho}}(x_s, a_s)$ formed from the V-trace estimate $v_{s+1}$ at the next state $x_{s+1}$. They use $q_s$ rather than $v_s$ as the target for $Q^{\pi_{\bar\rho}}(x_s, a_s)$ because, if the value estimate is exact at every state ($V = V^{\pi_{\bar\rho}}$), then $\mathbb{E}[q_s|x_s, a_s] = Q^{\pi_{\bar\rho}}(x_s, a_s)$, a property that the choice $q_t = v_t$ lacks (Section 4.2, p. 1410). Appendix A.3 of the supplementary material, "On the choice of $q_s$ in policy gradient", gives the same argument: with the value function exact at every state, $\mathbb{E}[q_s|x_s, a_s] = Q^{\pi_{\bar\rho}}(x_s, a_s)$, which fails for $v_t$.

## Expansion

Statement prerequisites:

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [n-step V-trace target](n-step-v-trace-target.md)
- [Policy evaluated by V-trace](policy-evaluated-by-v-trace.md)
- [Value of a stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stoch-value.md)
- [Action value of a stochastic policy](../../../performance-difference-lemma/stoch-qvalue.md)
- [Parameters of V-trace](parameters.md)
- [Trajectory segment for V-trace](segment.md)

Proof prerequisites:

- [n-step V-trace target](n-step-v-trace-target.md)
- [Policy evaluated by V-trace](policy-evaluated-by-v-trace.md)
- [Bellman consistency for stochastic policies](../../../stochastic-policies-and-discounted-occupancy/stoch-value-eq.md)
- [Action value of a stochastic policy](../../../performance-difference-lemma/stoch-qvalue.md)

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3.
