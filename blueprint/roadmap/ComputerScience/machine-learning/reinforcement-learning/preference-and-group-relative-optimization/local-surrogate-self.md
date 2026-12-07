# The local surrogate around a stochastic policy is exact at that policy

Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$ and let $\mu : S \to \mathbb{R}$ be initial state weights. For every stochastic
policy $\pi$, the local surrogate (`localSurrogate`) of the return of $\pi$ around $\pi$ is its
return, $L_\pi(\pi) = \eta(\pi)$, since $\sum_a \pi(a \mid s) A_\pi(s, a) = 0$ for every state
$s$.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 2, which states $L_{\pi_{\theta_0}}(\pi_{\theta_0}) = \eta(\pi_{\theta_0})$ for a parametrized policy.
