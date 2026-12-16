# Finite-dimensional marginals of the law of the infinite trajectory

Let a finite MDP have
states $S$, actions $A$ with sets $A(s)$ of available actions and transition probabilities
$p(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$, let $\pi$ be a history-dependent
randomized policy and let $s_0 \in S$. Under the law of the infinite trajectory
$(x_0, a_0, x_1, a_1, \dots)$ that $\pi$ generates from $s_0$, for every $t$ and every history
$h = (s'_0, a'_0, \dots, s'_t)$ of $t$ transitions, the probability that
$(x_0, a_0, \dots, x_t) = h$ is
$\prod_{j=0}^{t-1} \pi(a'_j \mid h_j) \, p(s'_{j+1} \mid s'_j, a'_j)$ when $s'_0 = s_0$, where
$h_j = (s'_0, a'_0, \dots, s'_j)$, and $0$ otherwise: the mass of $h$ under the finite trajectory
law.

In Lean, the event is `{ω | History.ofTrajectory ω t = h}` under `trajectoryMeasure M hM π s₀`,
and the finite trajectory law is `HistoryPolicy.law M hM π s₀ t`.

## Sources

- the trajectory of A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*, working draft of June 27, 2026, Section 1.1.1 (pp. 3–4); the source does not state this identity.
