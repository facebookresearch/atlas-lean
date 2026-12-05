# Chemical master equation for stochastic reaction networks

For a well-mixed finite chemical reaction network with molecule-count state space $\mathbb{N}^S$, the chemical master equation (CME) is the Kolmogorov forward differential equation governing the probability mass function $P(x, t) = \mathbb{P}(X(t) = x)$ of the continuous-time jump Markov chain.

**Definition.** Let $G = (S, \rho)$ be a finite chemical reaction network with species set $S$, reaction set $\rho$, reactant complexes $\mathrm{src}(r) \in \mathbb{N}^S$, product complexes $\mathrm{prod}(r) \in \mathbb{N}^S$, stoichiometric change vectors $\zeta_r = \mathrm{prod}(r) - \mathrm{src}(r) \in \mathbb{Z}^S$, and nonnegative propensity functions $a_r \colon \mathbb{N}^S \to [0, \infty)$ satisfying $a_r(x) = 0$ whenever $x_s < \mathrm{src}(r)_s$ for some $s \in S$. Extend $a_r(y) = 0$ and $P(y, t) = 0$ for $y \in \mathbb{Z}^S \setminus \mathbb{N}^S$.

The **chemical master equation (CME)** is the countable system of linear ordinary differential equations for $P(\cdot, t) \colon \mathbb{N}^S \to [0, 1]$ ($t \ge 0$),

$$\frac{d}{dt} P(x, t) = \sum_{r \in \rho} \bigl[ a_r(x - \zeta_r)\, P(x - \zeta_r, t) - a_r(x)\, P(x, t) \bigr] \qquad (x \in \mathbb{N}^S),$$

subject to an initial probability distribution $P(\cdot, 0) = \mu_0$ with $\sum_{x \in \mathbb{N}^S} \mu_0(x) = 1$.

*Remark.* Under non-explosivity of the underlying jump chain, its transient law $P(x, t) = \mathbb{P}(X(t) = x)$ is the minimal nonnegative solution of the CME and conserves total probability $\sum_{x \in \mathbb{N}^S} P(x, t) = 1$ for all $t \ge 0$.

## Depends on

- [Chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stochastic mass-action propensity](../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/propensity.md)
- [State after one reaction firing](../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/fire.md)
- [Generator of the mass-action chain on a finite state class](../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/class-generator.md)

## Proof depends on

None.

## Sources

- D. T. Gillespie, "A rigorous derivation of the chemical master equation", *Physica A* 188(1–3) (1992), 404–425, Sec. 4, Eq. (24). <https://doi.org/10.1016/0378-4371(92)90283-v>
- D. F. Anderson and T. G. Kurtz, *Stochastic Analysis of Biochemical Systems*, Springer (2015), Ch. 1, §1.2, Eq. (1.9). <https://doi.org/10.1007/978-3-319-16895-1>
- N. G. van Kampen, *Stochastic Processes in Physics and Chemistry*, 3rd ed., Elsevier (2007), Ch. V. <https://doi.org/10.1016/B978-0-444-52965-7.X5000-4>
