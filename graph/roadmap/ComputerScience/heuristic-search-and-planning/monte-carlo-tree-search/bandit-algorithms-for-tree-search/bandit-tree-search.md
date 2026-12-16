# Bandit tree search on a binary tree

Let $D \ge 1$ and consider the complete binary tree of depth $D$: the root has depth $0$, each node of depth $d < D$
has two children of depth $d + 1$, and the $2^D$ nodes of depth $D$ are the leaves, so the tree has
$N = 2^{D+1} - 1$ nodes. For a node $i$, $L(i)$ is the set of leaves below $i$, with $L(j) = \{j\}$ for a leaf $j$.
Each leaf $j$ carries a law $\nu_j$ on $[0, 1]$ with mean $\mu_j$. The value of a node $i$ is
$\mu_i = \max_{j \in L(i)} \mu_j$, the optimal value is $\mu^* = \mu_{\mathrm{root}}$, the gap of a node is
$\Delta_i = \mu^* - \mu_i$, and a node is optimal when $\Delta_i = 0$ and sub-optimal when $\Delta_i > 0$.

The rewards follow the [reward-stack model](../../../machine-learning/reinforcement-learning/multi-armed-bandits/reward-stack-model-of-a-stochastic-bandit.md)
of the stochastic bandit whose $2^D$ arms are the leaves: leaf $j$ has a stack $x_{j,1}, x_{j,2}, \dots$ of rewards
with law $\nu_j$, the stacks being independent, and the $s$-th visit of leaf $j$ yields $x_{j,s}$.

A bandit tree search is given by a bound $B_i$ for each node $i$, computed from the rounds already played. In each
round $t = 1, 2, \dots$ it runs a trajectory $i_0, i_1, \dots, i_D$ that starts at the root $i_0$ and ends at a leaf: for
$d = 1, \dots, D$, the node $i_d$ is a child of $i_{d-1}$ whose bound is largest, any such child being allowed. It
then receives the next reward of the stack of the leaf $I_t = i_D$. A node that no trajectory has visited yet has
the bound $+\infty$.

For a node $i$ and $t \ge 0$, $n_i(t)$ is the number of rounds among $1, \dots, t$ whose trajectory passes through
$i$, and for $1 \le s \le n_i(t)$, $X_{i,s}$ is the mean of the rewards of the first $s$ of these rounds. The
pseudo-regret after $n$ rounds is

$$
\bar R_n = n \mu^* - \sum_{t=1}^n \mu_{I_t} = \sum_{j \text{ leaf}} n_j(n)\, \Delta_j.
$$

## Depends on

- [Reward-stack model of a stochastic bandit](../../../machine-learning/reinforcement-learning/multi-armed-bandits/reward-stack-model-of-a-stochastic-bandit.md)

## Proof depends on

None. This page is a definition.

## Remarks

The source's claims beyond the statement above. Coquelin and Munos also define the regret
$R_n = \sum_{t=1}^n x_{i^*, n_{i^*}(t)} - \sum_{t=1}^n x_{I_t, n_{I_t}(t)}$ for an optimal leaf $i^*$; they note that
it has the same expectation as $\bar R_n$, and that the two stay close with high probability, by Azuma's inequality
(Section 1, p. 3). They say that trees with more than two actions per node are handled in the same way (p. 3).
The source states this without proof.

## Sources

- P.-A. Coquelin and R. Munos, "Bandit algorithms for tree search", in *Proceedings of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007)*, Vancouver, 2007; the version read is the HAL deposit, cited by the pages of its PDF file, whose first page is HAL's cover, <https://inria.hal.science/inria-00150207v1>: Section 1, Algorithm 1 (p. 2), and the binary tree of depth $D$, the leaf rewards in $[0, 1]$, the node values, the counts, the empirical means and the pseudo-regret (pp. 3–4).
  - **The rewards.** The source says that the successive visits of the leaves give i.i.d. rewards, writes $x_{j,s}$ for the $s$-th reward of leaf $j$, and uses that the leaf of round $t$ is determined by the earlier rewards (p. 3); the reward-stack model is that setting.
  - **Ties and unvisited nodes.** Algorithm 1 takes a child of largest bound and allows any child among ties (p. 2), so it fixes no rule among tied children. Its bounds are not defined at a node with no visit; the page gives such a node the bound $+\infty$, so that at every node both children are visited once before two finite bounds are compared there.
