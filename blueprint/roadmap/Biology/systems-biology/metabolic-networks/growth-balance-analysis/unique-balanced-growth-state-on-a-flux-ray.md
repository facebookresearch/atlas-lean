# Unique balanced growth state on a flux ray

This page concerns a cell in balanced exponential growth at fixed concentrations. It asks how many balanced growth states lie on the ray spanned by a flux vector that satisfies the mass balance.

**Setting (growth balance analysis).** A cell grows exponentially at rate $\mu$ with constant concentrations. Its $n$ active reactions are described by an active stoichiometric matrix $A \in \mathbb{R}^{(m+1)\times n}$ in mass-fraction units: row $P$ is the net production of total protein, rows $\alpha = 1, \dots, m$ the net production of reactants, and every column is mass balanced (negative entries sum to $-1$, positive entries to $+1$, unless the reaction exchanges mass with the exterior). Let $v \in \mathbb{R}^n$ (all $v_j \neq 0$) be the fluxes, $y = [P, a]^{\mathsf T} \in \mathbb{R}^{m+1}_{>0}$ the total protein and reactant mass concentrations, $p \in \mathbb{R}^n_{>0}$ the concentrations of the catalysing proteins, and $k_j(a) \neq 0$ given kinetic functions, written $k_j = k_j(a)$. A **balanced growth state** (BGS) at $y$ with growth rate $\mu \ge 0$ is a flux vector satisfying

$$A v = \mu\, y, \qquad P = \sum_{j=1}^n p_j, \qquad v_j = p_j\, k_j(a) \quad (j = 1, \dots, n).$$

**Theorem.** For fixed $y$ and any $v'$ with $A v' = \mu' y$ for some $\mu' \ge 0$ and $k_j v'_j > 0$ for all $j$, there is exactly one BGS of the form $\lambda v'$, $\lambda > 0$; if some $k_j v'_j \le 0$ there is none.

## Expansion

This holds because the mass balance $Av = \mu y$ is homogeneous in $(v, \mu)$ while the protein sum fixes the scale.

## Sources

- H. Dourado, M. J. Lercher, "An analytical theory of balanced cellular growth", Nature Communications 11 (2020) 1226, Methods, Theorem 1, <https://doi.org/10.1038/s41467-020-14751-w>, PMCID: PMC7060212.
