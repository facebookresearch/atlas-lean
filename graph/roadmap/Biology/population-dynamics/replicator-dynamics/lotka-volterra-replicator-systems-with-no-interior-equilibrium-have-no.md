# No interior equilibrium means no interior limit points

For the replicator equation $\dot x_i = x_i((Ax)_i - x\cdot Ax)$ on the simplex $S_n$: if there is no rest point in the interior of $S_n$, then every orbit converges to the boundary of $S_n$ (Hofbauer and Sigmund 2003, Theorem 4, last sentence). The same holds for Lotka–Volterra systems through the correspondence of Hofbauer (1981) (Hofbauer and Sigmund 2003, Theorem 3): the map $y_i = x_i/x_n$, $i = 1, \dots, n - 1$, from $\{x \in S_n : x_n > 0\}$ onto $\mathbb{R}^{n-1}_+$ maps orbits of the replicator equation onto orbits of $\dot y_i = y_i (r_i + \sum_j c_{ij} y_j)$ with $r_i = a_{in} - a_{nn}$ and $c_{ij} = a_{ij} - a_{nj}$; so an $(n-1)$-species Lotka–Volterra system with no equilibrium in the open positive orthant has no interior orbit with an $\omega$-limit point in the open orthant.

## Depends on

- [Solution of the replicator equation](is-solution.md)
- [Rest point of the replicator equation](is-rest-point.md)
- [Generalized Lotka–Volterra vector field](../replicator-and-lotka-volterra-equivalence/lv-field.md)
- [Orbital equivalence, replicator to Lotka–Volterra](../replicator-and-lotka-volterra-equivalence/replicator-orbit-equiv-lotka-volterra.md)
- [Orbital equivalence, Lotka–Volterra to replicator](../replicator-and-lotka-volterra-equivalence/lotka-volterra-orbit-equiv-replicator.md)

## Proof depends on

- [Affine equilibrium equations in Lotka–Volterra coordinates](evolutionary-game-and-replicator-dynamics/affine-equilibrium-equations-in-lotka-volterra-coordinates.md)

## Expansion

Use the affine equilibrium equations to express the absence of an interior replicator rest point as the absence of a zero of $y\mapsto r+Cy$ in the open positive orthant. It remains to separate the affine image of that orthant from zero, derive strict increase of a weighted sum of logarithms along positive Lotka–Volterra trajectories, and use that increase to exclude interior $\omega$-limit points. The transfer between the systems must account for the change of time.

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, Theorems 3 and 4. <https://doi.org/10.1090/S0273-0979-03-00988-1>
- Original result: J. Hofbauer, On the occurrence of limit cycles in the Volterra–Lotka equation, Nonlinear Anal. 5 (1981), 1003–1007. <https://doi.org/10.1016/0362-546x(81)90059-6> The orbit correspondence follows Theorem 3 of Hofbauer and Sigmund (2003).
