# Growing elementary growth states have full rank

This page concerns the active reactions of an elementary growth state of a growing cell at fixed concentrations. It asks whether the columns of its active stoichiometric matrix are linearly independent.

**Setting (growth balance analysis).** A cell grows exponentially at rate $\mu$ with constant concentrations. Its $n$ active reactions are described by an active stoichiometric matrix $A \in \mathbb{R}^{(m+1)\times n}$ in mass-fraction units: row $P$ is the net production of total protein, rows $\alpha = 1, \dots, m$ the net production of reactants, and every column is mass balanced (negative entries sum to $-1$, positive entries to $+1$, unless the reaction exchanges mass with the exterior). Let $v \in \mathbb{R}^n$ (all $v_j \neq 0$) be the fluxes, $y = [P, a]^{\mathsf T} \in \mathbb{R}^{m+1}_{>0}$ the total protein and reactant mass concentrations, $p \in \mathbb{R}^n_{>0}$ the concentrations of the catalysing proteins, and $k_j(a) \neq 0$ given kinetic functions. A **balanced growth state** (BGS) at $y$ with growth rate $\mu \ge 0$ is a flux vector satisfying

$$A v = \mu\, y, \qquad P = \sum_{j=1}^n p_j, \qquad v_j = p_j\, k_j(a) \quad (j = 1, \dots, n).$$

An **elementary growth state** (EGS) is a BGS that is an elementary flux mode (support-minimal feasible flux vector) of the linear problem obtained by freezing the composition $y$ and the effective rate constants $k_j(a)$. In that problem, a feasible flux vector is a $w$ with $A w = v_{\mathrm{bio}}\, y$ for some $v_{\mathrm{bio}} \ge 0$ whose entries run in the directions set by the signs of $k_j(a)$, that is, $k_j(a)\, w_j \ge 0$. It is support-minimal when it is not a positive combination of two feasible flux vectors that both have at least its zeros, one of them with more. A BGS or EGS may have growth rate $0$ (for instance a futile cycle with $Av = 0$); a BGS or EGS with $\mu > 0$ is called growing. A matrix has full column rank $n$ when its $n$ columns are linearly independent.

**Theorem.** The active stoichiometric matrix of a growing EGS ($\mu > 0$) has full column rank $n$.

## Expansion

This is the support-minimality of elementary modes. Suppose $Aw = 0$ for some nonzero $w$ supported in the support of a growing EGS $v$. Then $v + tw$ satisfies $A(v+tw) = \mu y$ with the same $\mu > 0$. For the first $t$ at which an entry vanishes, it has strictly smaller support, which contradicts minimality. For $\mu = 0$ the vector $v + tw$ can vanish identically, so the futile cycle escapes the argument. With growth rate $0$ allowed, the statement fails: a pair of opposite reactions converting $a_1$ into $a_2$ and back, run at equal flux, is an EGS with $Av = 0$ whose two columns are negatives of each other. The statement is therefore made for growing EGSs only.

## Sources

- H. Dourado, M. J. Lercher, "An analytical theory of balanced cellular growth", Nature Communications 11 (2020) 1226, Methods, Theorem 4, <https://doi.org/10.1038/s41467-020-14751-w>, PMCID: PMC7060212.
