# Hofbauer-Sandholm survival of dominated strategies under evolutionary dynamics

For any continuous, payoff-monotone and innovative evolutionary dynamic, there are games in which a strictly dominated strategy is played by a positive fraction of the population forever.

Consider evolutionary dynamics $\dot x = V_F(x)$ on the simplex of a single-population game $F$ that are continuous in $(F, x)$, satisfy positive correlation ($V_F(x) \ne 0 \Rightarrow V_F(x) \cdot F(x) > 0$), Nash stationarity ($V_F(x) = 0$ iff $x$ is a Nash equilibrium), and innovation (if $x$ is not Nash and some unused strategy is a best response, its growth rate is positive). Examples are the Brown–von Neumann–Nash, Smith and best-response-type dynamics.

**Theorem (Hofbauer and Sandholm, 2011).** For every such dynamic there is a game $F$ (the hypnodisk game augmented by a feeble twin strategy) with a strictly dominated strategy $k$, and an open set $U$ of initial conditions such that for every solution starting in $U$

$$
\liminf_{t \to \infty} x_k(t) > 0.
$$

Thus elimination of strictly dominated strategies, valid for imitative dynamics, fails for every dynamic in this broad class.

## Depends on

None.

## Proof depends on

- [Nash's theorem](../../../../../GameTheory/noncooperative-games/price-of-anarchy/mixed-nash-equilibria-nonempty.md)
- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Classes of evolutionary dynamics: continuity, positive correlation, Nash stationarity, innovation.
2. Construction of the hypnodisk game whose dynamics has an attracting annulus away from equilibrium.
3. Adding a feeble twin dominated strategy and proving its persistent survival by continuity.

## Sources

- [J. Hofbauer and W. H. Sandholm, *Survival of dominated strategies under evolutionary dynamics*, Theoretical Economics 6 (2011), 341-377](https://doi.org/10.3982/TE771)
