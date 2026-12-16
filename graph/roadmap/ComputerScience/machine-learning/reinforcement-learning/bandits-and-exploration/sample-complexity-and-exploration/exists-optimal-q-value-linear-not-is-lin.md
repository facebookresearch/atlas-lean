# Linear realizability of the optimal action values does not give a linear MDP

There are a
reward $r$ with values in $[0, 1]$, a transition kernel $P$ assigning to each pair $(x, a)$ a
probability mass function $P(\cdot \mid x, a)$, and a feature map $\phi$ into $\mathbb{R}^1$, on
one state $x$ and two actions, with the following properties. Let $V_k$ be the finite-horizon
optimal value with $k$ steps remaining ($k$ steps of undiscounted value iteration from the zero
terminal value) and $Q_k(x, a) = r(x, a) + \sum_{x'} P(x' \mid x, a) V_k(x')$, so that $Q_k$ gives
the optimal action values with $k + 1$ steps remaining, by the Bellman optimality equation, of
the stationary episodic Markov decision process with reward $r$ and kernel $P$: at the stage
$h \in \{0, \dots, H - 1\}$ of an episode of $H$ stages they are $Q_{H - 1 - h}$.

1. Every $Q_k$ is linear in the features: $Q_k(x, a) = \phi(x, a)^{\mathsf T} w_k$ for some
$w_k \in \mathbb{R}^1$.
2. No signed measure $\mu$ represents the kernel, read as probability measures:
$P(B \mid x, a) = \phi(x, a) \, \mu(B)$ fails for some pair $(x, a)$ and some measurable set $B$.
3. Hence, for every horizon $H \ge 1$, the episodic Markov decision process with the kernel $P$,
read as the transition kernel $(x, a) \mapsto P(\cdot \mid x, a)$ (measurable, as every map on a
finite space with every subset measurable is), and the reward $r$ at every stage is not a linear
MDP with feature map $\phi$.

Proof idea: the witness of part 2 of the Bellman-closure theorem for linear action values, with
zero reward, the only kernel on one state and the features $1$ and $0$ of the two actions, has
every optimal action value equal to $0$, while signed measures that represent its kernel would
give the vectors $(\mu(\{x'\}))$ of a kernel linear in the features, which would give mass $0$ to
the state after the action of feature $0$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Assumption A (the linear MDP) and Eq. (2) (the Bellman optimality equation); the source does not state this result.
