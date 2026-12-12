# Rewards of a linear MDP with features in the probability simplex

Let $\iota$ be a finite
type and $\phi : S \times A \to \mathbb{R}^\iota$ a feature map whose values lie in the probability
simplex $\{\psi : \psi_i \ge 0, \ \sum_i \psi_i = 1\}$, and consider the rewards
$\langle \phi(x, a), \theta \rangle$ of vectors $\theta \in \mathbb{R}^\iota$.

1. The bound $\lVert \theta \rVert_\infty \le 1$ allows negative rewards: some $\theta$ with
$\lvert \theta_i \rvert \le 1$ for every $i$ gives the reward $-1$ at every pair $(x, a)$ (for
instance $\theta = (-1, \dots, -1)$).
2. If $\theta \in [0, 1]^\iota$, every reward $\langle \phi(x, a), \theta \rangle$ lies in $[0, 1]$.
3. If every standard basis vector $e_i$ is a value of $\phi$, the rewards all lie in $[0, 1]$ if
and only if $\theta \in [0, 1]^\iota$.
4. The same holds when every point of the probability simplex is a value of $\phi$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Example 2.2, which builds linear MDPs from features in the probability simplex with any $\theta_h$ such that $\lVert \theta_h \rVert_\infty \le 1$; the source does not state this result.
