# Ellison's radius-coradius theorem on waiting times to long-run equilibria

If the radius of a union of limit sets exceeds its modified coradius, the long-run distribution concentrates there and the expected waiting time to reach it grows like ε to the minus coradius.

Let $P^\varepsilon$ be a family of irreducible Markov chains on a finite state space converging to $P^0$, with mutation costs $c(x, y) \ge 0$ such that $P^\varepsilon_{xy} \asymp \varepsilon^{c(x,y)}$. For a union $\Omega$ of limit sets of $P^0$, the radius $R(\Omega)$ is the minimal cost of a path leaving the basin of $\Omega$, and the modified coradius $CR^*(\Omega)$ is the maximum over initial states of the minimal modified cost of a path into $\Omega$, where the costs of passing through intermediate limit sets are discounted by their radii.

**Theorem (Ellison, 2000).** If $R(\Omega) > CR^*(\Omega)$, then every stochastically stable state lies in $\Omega$, and for every initial state $x$ the expected waiting time $W(x, \Omega, \varepsilon)$ to reach $\Omega$ satisfies

$$
W(x, \Omega, \varepsilon) = O\bigl(\varepsilon^{-CR^*(\Omega)}\bigr) \quad (\varepsilon \to 0).
$$

Since $CR^*(\Omega) \le CR(\Omega)$, step-by-step evolution through intermediate states can reach the long-run equilibrium much faster than a single large jump.

## Depends on

None.

## Proof depends on

- [Markov chain tree theorem](../../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)
- [Absorption probabilities of finite Markov chains](../../../../../Probability/markov-chains/absorption-probabilities-of-finite-markov-chains/measure-real-exists-eq-absorption-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Perturbed Markov chains of evolution with mutation costs.
2. Definitions of radius, coradius and modified coradius of unions of limit sets.
3. Proof of stochastic stability and of the waiting-time bound when R exceeds CR*.

## Sources

- [G. Ellison, *Basins of attraction, long-run stochastic stability, and the speed of step-by-step evolution*, Rev. Econ. Stud. 67 (2000), 17-45](https://doi.org/10.1111/1467-937X.00119)
