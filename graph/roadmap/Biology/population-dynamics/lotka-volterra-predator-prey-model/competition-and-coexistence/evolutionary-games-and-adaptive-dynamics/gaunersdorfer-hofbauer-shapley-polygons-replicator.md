# Gaunersdorfer-Hofbauer Shapley polygons and time averages of the replicator equation

For three-strategy cyclic games whose replicator dynamics has an attracting heteroclinic cycle, time averages of interior orbits do not converge but accumulate on the Shapley polygon traced by fictitious play.

Let $A$ be a $3 \times 3$ payoff matrix of rock–paper–scissors type, normalized with zero diagonal, $a_{i+1, i} > 0 > a_{i, i+1}$ (indices mod 3), so the replicator dynamics $\dot x_i = x_i((Ax)_i - x \cdot Ax)$ on the simplex has a heteroclinic cycle through the vertices, and assume the cycle is attracting, $\prod_i |a_{i, i+1}| > \prod_i a_{i+1, i}$, and the game has a unique interior Nash equilibrium.

**Theorem (Gaunersdorfer and Hofbauer, 1995).** For every interior orbit not equal to the equilibrium, the time averages $\bar x(T) = T^{-1}\int_0^T x(t)\,dt$ do not converge; their set of accumulation points is the Shapley triangle, the periodic orbit of the best-response dynamics (fictitious play) of the game:

$$
\bigcap_{T_0 > 0}\overline{\{\bar x(T) : T \ge T_0\}} = \text{Shapley triangle of } A.
$$

Thus the long-run averages of the replicator dynamics coincide with the limit cycle of fictitious play in this class of games.

## Depends on

None.

## Proof depends on

- [Time averages of interior Lotka–Volterra and replicator orbits](../../../../../Biology/population-dynamics/replicator-dynamics/time-averages-of-interior-lotka-volterra-replicator-orbits-converge-to.md)
- [Simultaneous discrete fictitious play](../../../../../ComputerScience/machine-learning/online-learning-and-boosting/follow-the-leader-and-fictitious-play/is-fictitious-play.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Replicator dynamics for cyclic 3 × 3 games and attracting heteroclinic cycles.
2. Asymptotics of passage times near the vertices and the time averages along the cycle.
3. Identification of the limit set of time averages with the Shapley triangle of the best-response dynamics.

## Sources

- [A. Gaunersdorfer and J. Hofbauer, *Fictitious play, Shapley polygons, and the replicator equation*, Games Econom. Behav. 11 (1995), 279-303](https://doi.org/10.1006/game.1995.1052)
