# Thattai-van Oudenaarden optimal stochastic switching in fluctuating environments

A population of cells switching stochastically between two phenotypes in an alternating environment can outgrow a homogeneous population, with optimal switching rates tuned to the environment.

Let cells switch between phenotypes $A$ and $B$ at rates $k_A$ ($A \to B$) and $k_B$ ($B \to A$), where in environment $1$ phenotype $A$ grows at rate $\gamma_1$ and $B$ at rate $\gamma_1 - \delta_1$, and in environment $2$ the roles reverse with rates $\gamma_2$ and $\gamma_2 - \delta_2$, $\delta_i > 0$. The environment alternates with durations $T_1$ and $T_2$, and the population growth rate $\Lambda(k_A, k_B)$ is the average exponential growth rate over a cycle.

**Theorem (Thattai and van Oudenaarden, 2004).** The function $\Lambda$ is maximized at strictly positive switching rates whenever the environment changes sufficiently often relative to the fitness differences, so a heterogeneous population outgrows the best homogeneous one; for slowly changing environments with large fitness differences, the optimal rates satisfy

$$
k_A^{\mathrm{opt}} \approx \frac{1}{T_1}, \qquad k_B^{\mathrm{opt}} \approx \frac{1}{T_2},
$$

matching switching to the environmental frequencies; when the environment changes much faster than the response time of the population, switching provides no advantage.

## Depends on

None.

## Proof depends on

- [Stability of periodic linear systems from Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-periodic-linear-systems-from-floquet-multipliers.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-phenotype switching growth model in an alternating environment.
2. Long-term growth rate via the monodromy matrix of the periodic linear system.
3. Optimality of nonzero switching and matching of switching to environmental rates.

## Sources

- [M. Thattai and A. van Oudenaarden, *Stochastic gene expression in fluctuating environments*, Genetics 167 (2004), 523-530](https://doi.org/10.1534/genetics.167.1.523)
