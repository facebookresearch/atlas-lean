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

The source's claims beyond the statement above. Jin and coauthors take a measurable state space $\mathcal{S}$, possibly
infinite, a finite action set $\mathcal{A}$ of cardinality $A$, deterministic rewards
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ at each step $h$, and an initial state $x_1$
chosen arbitrarily by an adversary in each episode (Section 2, p. 4). They present the algorithm as
least-squares value iteration (LSVI) made optimistic by upper-confidence bounds (UCB); they note
that line 6 only records how the action value $Q_h$ depends on the parameters $\mathbf{w}_h$ and
$\Lambda_h$, so that nothing has to be updated there, and that the algorithm adds the exploration
bonus $\beta(\boldsymbol{\phi}^\top \Lambda_h^{-1} \boldsymbol{\phi})^{1/2}$, where $\beta$ is a
scalar and $\Lambda_h$ is the matrix of the ridge-regularized least-squares fit at step $h$
(Section 3, p. 6).

## Related topics

- [Ridge estimate](../../../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Ridge objective](../../../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge.md)

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Section 2 (the protocol) and Algorithm 1, lines 1–8. The source takes a measurable state space, a finite action set and rewards in $[0, 1]$, and numbers episodes and steps from $1$; here $S$ and $A$ are any sets, the rewards any real functions, and $\lambda$ and the $\beta_k$ any real numbers.
