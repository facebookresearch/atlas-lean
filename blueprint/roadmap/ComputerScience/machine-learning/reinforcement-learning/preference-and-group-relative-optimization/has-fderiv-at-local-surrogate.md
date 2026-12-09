# The local surrogate matches the return of a stochastic policy to first order

Let $M$ be a
Markov decision process with a finite set of states $S$, a finite set of actions $A$, real rewards
and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$ and let $\mu : S \to \mathbb{R}$ be initial state weights. Let $E$ be a real
normed space, such as $\mathbb{R}^d$, let $t \mapsto \pi_t$ be a family of stochastic policies
indexed by $t \in E$ and let $x \in E$. Suppose that every action probability
$t \mapsto \pi_t(a \mid s)$ has a Fréchet derivative at $x$. Then the return
$t \mapsto \eta(\pi_t)$ (`policyObjective`) is differentiable at $x$, and the local surrogate
$t \mapsto L_{\pi_x}(\pi_t)$ around $\pi_x$ (`localSurrogate`) has at $x$ the same Fréchet
derivative.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 2, equation (4), which states $\nabla_\theta L_{\pi_{\theta_0}}(\pi_\theta)|_{\theta = \theta_0} = \nabla_\theta \eta(\pi_\theta)|_{\theta = \theta_0}$ for policies $\pi_\theta(a \mid s)$ differentiable in a parameter vector $\theta$.
