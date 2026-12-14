# Runs of LSVI-UCB

Let $S$ and $A$ be sets of states and actions, $H$ the horizon,
$\phi : S \times A \to \mathbb{R}^\iota$ a feature map into the Euclidean space of a finite type
$\iota$, $r_h$ the rewards of the stages $h < H$, $\lambda \in \mathbb{R}$ and $(\beta_k)_k$ bonus
multipliers. A history $\omega$, $\omega(k, h) = (x^k_h, a^k_h)$ with episodes
and stages numbered from $0$, is a run of LSVI-UCB for $K$ episodes if, in every episode $k < K$
and at every stage $h < H$, the action is greedy for the optimistic action values of episode $k$:

$$Q^k_h(x^k_h, b) \le Q^k_h(x^k_h, a^k_h) \qquad \text{for every action } b,$$

where $Q^k_h$ comes from the backward sweep over the episodes $\tau < k$ of $\omega$. The
definition constrains only the actions: the initial states $x^k_0$ are arbitrary, as when an
adversary chooses them, and the next states $x^k_{h+1}$ are the ones the environment returns,
which an episodic Markov decision process draws from its transition kernel at
$(x^k_h, a^k_h)$.

## Remarks

The source's claims beyond the statement above. Jin and coauthors assume that "$\mathcal{S}$ is a measurable space with possibly
infinite number of elements and $\mathcal{A}$ is a finite set with cardinality $A$", that
"$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ is the deterministic reward function at step
$h$" and that "In each episode, an initial state $x_1$ is picked arbitrarily by an adversary."
(Section 2, p. 4). They describe the algorithm as "an optimistic modification of Least-Square
Value Iteration (LSVI), where the optimism is realized by Upper-Confidence Bounds (UCB)", and
write: "Line 6 specifies the dependency of the action-value function $Q_h$ on the parameters
$\mathbf{w}_h$ and $\Lambda_h$, and no actual updates need to be performed." and "Algorithm 1
additionally adds an UCB bonus term of form
$\beta(\boldsymbol{\phi}^\top \Lambda_h^{-1} \boldsymbol{\phi})^{1/2}$ to encourage exploration,
where $\Lambda_h$ is the Gram matrix of the regularized least-squares problem, and $\beta$ is a
scalar." (Section 3, p. 6).

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Section 2 (the protocol) and Algorithm 1, lines 1–8. The source takes a measurable state space, a finite action set and rewards in $[0, 1]$, and numbers episodes and steps from $1$; here $S$ and $A$ are any sets, the rewards any real functions, and $\lambda$ and the $\beta_k$ any real numbers.
