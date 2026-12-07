# Balanced growth states as averages of EGSs

This page concerns the set of balanced growth states of a growing cell at fixed concentrations. It asks how any balanced growth state relates to the elementary growth states at the same concentrations, including how their growth rates relate.

**Setting (growth balance analysis).** A cell grows exponentially at rate $\mu > 0$ with constant concentrations. Its $n$ active reactions are described by an active stoichiometric matrix $A \in \mathbb{R}^{(m+1)\times n}$ in mass-fraction units: row $P$ is the net production of total protein, rows $\alpha = 1, \dots, m$ the net production of reactants, and every column is mass balanced (negative entries sum to $-1$, positive entries to $+1$, unless the reaction exchanges mass with the exterior). Let $v \in \mathbb{R}^n$ (all $v_j \neq 0$) be the fluxes, $y = [P, a]^{\mathsf T} \in \mathbb{R}^{m+1}_{>0}$ the total protein and reactant mass concentrations, $p \in \mathbb{R}^n_{>0}$ the concentrations of the catalysing proteins, and $k_j(a) \neq 0$ given kinetic functions. A **balanced growth state** (BGS) at $y$ with growth rate $\mu > 0$ is a flux vector satisfying

$$A v = \mu\, y, \qquad P = \sum_{j=1}^n p_j, \qquad v_j = p_j\, k_j(a) \quad (j = 1, \dots, n).$$

An **elementary growth state** (EGS) is a BGS that is an elementary flux mode (support-minimal feasible flux vector) of the linear problem obtained by freezing the composition $y$ and the effective rate constants $k_j(a)$. In that problem, a feasible flux vector is a $w$ with $A w = v_{\mathrm{bio}}\, y$ for a biomass production rate $v_{\mathrm{bio}}$, whose entries run in the directions set by the signs of $k_j(a)$, that is, $k_j(a)\, w_j \ge 0$. It is support-minimal when it is not a positive combination of two feasible flux vectors that both have at least its zeros, one of them with more. An EGS that uses only some of the reactions of a BGS is extended by zero fluxes to all of its reactions, and $v^{(l)}$ denotes such an extended EGS.

**Theorem.** Every BGS at $y$ is a weighted average $\sum_l w_l v^{(l)}$ ($w_l > 0$, $\sum_l w_l = 1$) of EGSs at the same $y$, and its growth rate is the same weighted average of their growth rates.

## Expansion

This follows from the decomposition of a feasible flux vector of an irreversible flux cone into elementary flux modes. Each mode is rescaled to a BGS by the uniqueness of the BGS along each ray, and the weights must sum to one because only one BGS lies on each ray.

## Sources

- H. Dourado, M. J. Lercher, "An analytical theory of balanced cellular growth", Nature Communications 11 (2020) 1226, Methods, Theorem 3, <https://doi.org/10.1038/s41467-020-14751-w>, PMCID: PMC7060212.
