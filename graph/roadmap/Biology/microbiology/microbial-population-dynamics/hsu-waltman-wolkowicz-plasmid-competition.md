# Hsu-Waltman-Wolkowicz global analysis of plasmid-bearing versus plasmid-free competition

In a chemostat, plasmid-bearing organisms that lose the plasmid at division and grow no faster than plasmid-free organisms are driven out, while the plasmid-free organism persists.

Let $S' = (S^0 - S)D - x\,f_1(S)/\gamma_1 - y\,f_2(S)/\gamma_2$, $x' = x\bigl((1 - q)f_1(S) - D\bigr)$, $y' = y(f_2(S) - D) + qxf_1(S)$, where $x$ and $y$ are plasmid-bearing and plasmid-free densities, $q \in (0, 1)$ is the fraction of divisions losing the plasmid, $D, S^0, \gamma_i > 0$ and $f_i(S) = m_iS/(a_i + S)$ are Monod functions.

**Theorem (Hsu, Waltman and Wolkowicz, 1994).** Let $\lambda_1$ and $\lambda_2$ be the break-even concentrations $(1 - q)f_1(\lambda_1) = D$ and $f_2(\lambda_2) = D$. If $\lambda_2 < \lambda_1$ and $\lambda_2 < S^0$ (in particular if $f_1 \le f_2$, the plasmid imposing a growth burden), then every solution with $x(0) + y(0) > 0$ converges to the plasmid-free equilibrium:

$$
\lim_{t \to \infty}x(t) = 0, \qquad \lim_{t \to \infty}\bigl(S(t), y(t)\bigr) = \bigl(\lambda_2, \gamma_2(S^0 - \lambda_2)\bigr).
$$

Solutions with $x(0) = y(0) = 0$ converge to washout $(S^0, 0, 0)$. Because segregation continually creates plasmid-free cells, the plasmid-free organism is never excluded when it can survive alone.

## Depends on

None.

## Proof depends on

- [Competitive exclusion in the chemostat](../../../Biology/population-dynamics/chemostat/competitive-exclusion-in-the-chemostat.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Chemostat model with plasmid loss on division.
2. Equilibria, reduction by conservation and the ordering of break-even concentrations.
3. Global convergence to the plasmid-free equilibrium for solutions with biomass present.

## Sources

- [S. B. Hsu, P. Waltman and G. S. K. Wolkowicz, *Global analysis of a model of plasmid-bearing, plasmid-free competition in a chemostat*, J. Math. Biol. 32 (1994), 731-742](https://doi.org/10.1007/bf00163024)
