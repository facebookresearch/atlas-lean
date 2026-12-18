# Chesson's coexistence inequality: niche overlap bounds the fitness ratio

Two Lotka–Volterra competitors invade each other, and then coexist stably, exactly when niche overlap is smaller than the fitness ratio and its reciprocal; strict versions of the same two invasion tests give exclusion or bistability.

Let $\dot N_i/N_i = r_i(1 - \alpha_{ii}N_i - \alpha_{ij}N_j)$ for $\{i, j\} = \{1, 2\}$, with $r_i > 0$ and $\alpha_{ij} > 0$. The niche overlap $\rho$ and fitness ratio $\kappa_1/\kappa_2$ are defined in the display; the invasion growth rate of species $2$ into species $1$ alone is positive iff $\kappa_1/\kappa_2 < 1/\rho$, and that of species $1$ into species $2$ iff $\kappa_1/\kappa_2 > \rho$.

**Theorem (Chesson, 2000).** Both species have positive invasion growth rates, and then they coexist at a globally attracting positive equilibrium, if and only if

$$
\rho = \sqrt{\frac{\alpha_{12}\alpha_{21}}{\alpha_{11}\alpha_{22}}}, \qquad \frac{\kappa_1}{\kappa_2} = \sqrt{\frac{\alpha_{22}\alpha_{21}}{\alpha_{11}\alpha_{12}}}, \qquad \rho < \frac{\kappa_1}{\kappa_2} < \frac{1}{\rho}.
$$

If $\kappa_1/\kappa_2 > \max(\rho, 1/\rho)$, species $1$ excludes species $2$ from all initial states with both present (symmetrically for species $2$), and if $1/\rho < \kappa_1/\kappa_2 < \rho$, which requires $\rho > 1$, the outcome is bistable; the boundary cases $\kappa_1/\kappa_2 \in \{\rho, 1/\rho\}$ need separate analysis (for example $\alpha_{11} = \alpha_{22} = \alpha_{21} = 1$, $\alpha_{12} = 1/2$ gives $\kappa_1/\kappa_2 = 1/\rho$ and species $1$ still excludes species $2$); for example $\alpha_{11} = \alpha_{22} = 1$, $\alpha_{12} = \alpha_{21} = 2$ gives $\rho = 2$, $\kappa_1/\kappa_2 = 1$ and bistability. Mechanisms reducing $\rho$ are stabilizing and those moving $\kappa_1/\kappa_2$ towards $1$ are equalizing.

## Depends on

None.

## Proof depends on

- [Global outcomes of two-species Lotka–Volterra competition](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/competition-and-coexistence/two-species-lotka-volterra-competition-complete-global-outcome-classif.md)
- [Diagonal stability and global stability of Lotka–Volterra equilibria](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/competition-and-coexistence/goh-volterra-lyapunov-diagonal-stability-implies-global-stability-of-t.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lotka–Volterra competition coefficients, niche overlap and fitness ratio.
2. Invasion growth rates of each species expressed through rho and kappa_1/kappa_2.
3. Mutual invasibility from the two invasion tests, and exclusion or bistability under their strict versions via the global two-species classification.

## Sources

- [P. Chesson, *Mechanisms of maintenance of species diversity*, Annu. Rev. Ecol. Syst. 31 (2000), 343-366](https://doi.org/10.1146/annurev.ecolsys.31.1.343)
