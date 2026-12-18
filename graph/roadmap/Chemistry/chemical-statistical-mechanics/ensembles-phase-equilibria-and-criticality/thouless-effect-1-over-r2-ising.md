# Aizenman-Chayes-Chayes-Newman Thouless Effect for 1/r^2 Ising Chains

For one-dimensional Ising chains with ferromagnetic couplings asymptotic to $J^{+} n^{-2}$, the spontaneous magnetization is either zero or satisfies $\beta J^{+} m^{\ast 2} \ge 1$, so it must jump discontinuously at the transition.

Let $J : \{1, 2, \dots\} \to [0, \infty)$ be such that the limit

$$
J^{+} = \lim_{n \to \infty} n^2 J(n)
$$

exists and $0 < J^{+} < \infty$, so in particular $\sum_{n} J(n) < \infty$. Consider the Ising chain on $\mathbb{Z}$ with energy $-\tfrac12 \sum_{i < j} J(j - i) (\sigma_i \sigma_j - 1)$, each pair counted once, at inverse temperature $\beta \ge 0$, let $m^\ast(\beta)$ be its plus-state spontaneous magnetization, and $\beta_c = \inf\{ \beta \ge 0 : m^\ast(\beta) > 0 \} \in (0, \infty]$. Then for every $\beta \ge 0$,

$$
m^\ast(\beta) = 0 \quad \text{or} \quad \beta J^{+} m^\ast(\beta)^2 \ge 1 .
$$

Moreover $m^\ast(\beta) = 0$ whenever $\beta J^{+} \le 1$, so $\beta_c \ge 1/J^{+}$, and if $\beta_c < \infty$ then

$$
m^\ast(\beta_c) \ge (\beta_c J^{+})^{-1/2} > 0 ,
$$

so $m^\ast$ jumps from $0$ to a positive value at $\beta_c$. For $J(n) = n^{-2}$ the transition exists, $\beta_c < \infty$, by the Frohlich-Spencer theorem.

## Context

Thouless predicted that inverse-square interactions in one dimension give a transition that is continuous in the energy yet has a discontinuous order parameter, a mechanism later recognised as kin to the Kosterlitz-Thouless transition and relevant to Kondo and dissipative two-level systems. The theorem makes this prediction rigorous and gives a sharp quantitative form of the jump.

## Depends on

None.

## Proof depends on

None.

## Expansion

The dichotomy is proved through the Fortuin-Kasteleyn random-cluster representation, in which the Ising magnetization is the probability that the origin belongs to the infinite cluster of a long-range random-cluster (dependent percolation) model with bond probabilities $1 - e^{-\beta J(n)}$ in this normalisation. For one-dimensional long-range percolation with $\lim_n n^2 p_n = \beta^{+}$, Aizenman and Newman show that the percolation density $\theta$ satisfies $\theta = 0$ or $\beta^{+} \theta^2 \ge 1$, using renormalisation of the number of bonds connecting large clusters across a cut; the random-cluster comparison transfers this bound to the Ising magnetization with $\beta^{+}$ replaced by $\beta J^{+}$. The absence of order for $\beta J^{+} \le 1$ is the corresponding percolation statement transferred the same way, and the jump follows because $m^\ast$ is right-continuous in $\beta$ as an infimum of continuous nondecreasing finite-volume plus magnetizations. Prerequisites are the Fortuin-Kasteleyn representation for long-range Ising models, FKG and stochastic-domination comparisons, the Aizenman-Newman long-range percolation dichotomy, and the Frohlich-Spencer existence theorem.

## Sources

- [M. Aizenman, J. T. Chayes, L. Chayes and C. M. Newman, Discontinuity of the magnetization in one-dimensional 1/|x-y|^2 Ising and Potts models, J. Stat. Phys. 50 (1988), 1-40](https://doi.org/10.1007/BF01022985)
- [J. Fröhlich and T. Spencer, The phase transition in the one-dimensional Ising model with 1/r^2 interaction energy, Commun. Math. Phys. 84 (1982), 87-101](https://doi.org/10.1007/BF01208373)
