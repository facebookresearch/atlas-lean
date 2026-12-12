# Tabular MDPs are linear MDPs

Let $S$ and $A$ be finite, with any σ-algebras, and consider
an episodic Markov decision process with states $S$ and actions $A$: Markov kernels $\mathbb{P}_h$
from $S \times A$ to $S$ and measurable rewards $r_h$ with values in $[0, 1]$. It is a linear MDP
with $d = |S||A|$ and the feature map $\phi(x, a) = e_{(x, a)}$, the standard basis vector of
$\mathbb{R}^{S \times A}$ at the pair $(x, a)$. At every stage $h$, the signed measures
$\mu_h^{(x, a)} = \mathbb{P}_h(\cdot \mid x, a)$ and the vector
$\theta_h = (r_h(x, a))_{(x, a) \in S \times A}$ represent its transitions and rewards within the
normalization.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Example 2.1.
