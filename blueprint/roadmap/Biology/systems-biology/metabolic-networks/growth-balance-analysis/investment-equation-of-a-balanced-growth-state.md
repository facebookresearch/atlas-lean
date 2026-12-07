# Investment equation of a balanced growth state

This page concerns a balanced growth state whose active stoichiometric matrix has no dependent reactants. It asks how the fluxes of that state depend on the growth rate and on the total protein and reactant concentrations.

**Setting (growth balance analysis).** A cell grows exponentially at rate $\mu$ with constant concentrations. Its $n$ active reactions are described by an active stoichiometric matrix $A \in \mathbb{R}^{(m+1)\times n}$ in mass-fraction units: row $P$ is the net production of total protein, rows $\alpha = 1, \dots, m$ the net production of reactants, and every column is mass balanced (negative entries sum to $-1$, positive entries to $+1$, unless the reaction exchanges mass with the exterior). Let $v \in \mathbb{R}^n$ (all $v_j \neq 0$) be the fluxes, $y = [P, a]^{\mathsf T} \in \mathbb{R}^{m+1}_{>0}$ the total protein and reactant mass concentrations, $p \in \mathbb{R}^n_{>0}$ the concentrations of the catalysing proteins, and $k_j(a) \neq 0$ given kinetic functions. A **balanced growth state** (BGS) at $y$ with growth rate $\mu \ge 0$ is a flux vector satisfying

$$A v = \mu\, y, \qquad P = \sum_{j=1}^n p_j, \qquad v_j = p_j\, k_j(a) \quad (j = 1, \dots, n).$$

A matrix has full column rank $n$ when its $n$ columns are linearly independent. When $A$ is square and invertible, the entries $(A^{-1})_{ji}$ of its inverse are indexed by the reactions $j$ and the components $i \in \{P, 1, \dots, m\}$.

**Theorem.** Suppose $A$ is square and invertible (no dependent reactants), and write $x = [P, a]^{\mathsf T}$. Then the fluxes of a BGS at $x$ with active matrix $A$ are
$$v = \mu\, A^{-1} x.$$
For a general $A$ of full column rank the same formula holds with $A^{-1}$ replaced by $B^{-1}$, where $B$ is an invertible $n \times n$ submatrix of rows of $A$ and $x$ is the corresponding vector of independent concentrations.

## Expansion

Multiply $Av = \mu x$ by $A^{-1}$. The entry $(A^{-1})_{ji}$ is the share of flux $v_j$ invested in offsetting the growth dilution of component $i$, so $A^{-1}$ is called the investment (dilution) matrix.

## Sources

- H. Dourado, M. J. Lercher, "An analytical theory of balanced cellular growth", Nature Communications 11 (2020) 1226, Methods, Theorem 5 (Results, Eq. (4)), <https://doi.org/10.1038/s41467-020-14751-w>, PMCID: PMC7060212.
