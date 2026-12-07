# The transitions of a linear MDP can have infinitely many degrees of freedom

Let $S$ be an
infinite measurable space in which singletons are measurable, $A$ a nonempty measurable space,
$H \ge 1$, and
take $d = 1$ with the constant feature map $\phi(x, a) = 1$. Then the transition kernels
$\mathbb{P}_h(\cdot \mid x, a)$ of the linear MDPs with feature map $\phi$, at all stages and
pairs $(x, a)$ and read as signed measures, span an infinite-dimensional real vector space: no
finite number of parameters, entering linearly, describes them, although $\phi$ is fixed and
$d = 1$.

Proof idea: for every $y \in S$, the process whose transition kernels are constant, equal to the
Dirac measure $\delta_y$, with zero rewards, is a linear MDP with feature map $\phi$ (with
$\mu_h = \delta_y$), and the Dirac measures $\delta_y$, $y \in S$, are linearly independent.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Section 2.1, the remark after Assumption A that the transition model of a linear MDP can still have infinite degrees of freedom since the measures $\mu_h$ are unknown.
