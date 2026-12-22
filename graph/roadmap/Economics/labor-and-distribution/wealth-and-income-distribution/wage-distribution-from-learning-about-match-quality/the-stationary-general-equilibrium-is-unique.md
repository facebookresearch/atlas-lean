
# The stationary general equilibrium is unique

In the [job-matching economy with learning](job-matching-economy-with-learning.md), for each job-finding rate $\lambda > 0$ let $J(p_0 \mid \lambda)$ be the rents of a new match given by [the rents and the separation threshold](rents-and-the-separation-threshold.md). A *stationary general equilibrium* is a job-finding rate $\lambda^*$ satisfying free entry,

$$J(p_0 \mid \lambda^*)\, (\lambda^*)^{-\eta/(1 - \eta)} = \kappa,$$

together with the values, wages, threshold and ergodic density that $\lambda^*$ determines. There is exactly one stationary general equilibrium, and it has positive employment.

## Depends on

- [Job-matching economy with learning about match quality](job-matching-economy-with-learning.md)
- [Rents and the separation threshold](rents-and-the-separation-threshold.md)

## Proof depends on

- [Rents and the separation threshold](rents-and-the-separation-threshold.md): a proof prerequisite.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): a proof prerequisite.
- [The ergodic density of beliefs](the-ergodic-density-of-beliefs.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- [the rents and the separation threshold](rents-and-the-separation-threshold.md) is proved (proof prerequisite);
- $\lambda \mapsto J(p_0 \mid \lambda)$ is shown to be continuous and strictly decreasing, from a positive value as $\lambda \to 0$ to $0$ as $\lambda \to \infty$. Then the left side of free entry decreases from $\infty$ to $0$, which gives existence and uniqueness of $\lambda^*$ by the intermediate value theorem (proof obligation);
- positive employment is derived from the ergodic density at $\lambda^*$ (proof obligation).

## Sources
- G. Moscarini, "Job matching and the wage distribution", *Econometrica* 73(2):481–516, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00586.x> (version read: the typeset journal article): Section 7, the matching function (7.2), free entry (7.3), the definition of a stationary general equilibrium, and Proposition 6 with the argument before it. The definition here is for the economy without on-the-job search.
