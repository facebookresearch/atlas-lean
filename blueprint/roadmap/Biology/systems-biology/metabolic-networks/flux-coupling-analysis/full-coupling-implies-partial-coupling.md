# Full coupling implies partial coupling

This page compares two flux coupling types between unblocked reactions of a metabolic network. It asks whether two reactions whose fluxes are proportional at every steady state must also be partially coupled.

A metabolic network $(S, \mathrm{Irr})$ consists of an $m \times n$ stoichiometric matrix $S$, with $m$ internal metabolites (rows) and $n$ reactions (columns), and a set $\mathrm{Irr} \subseteq \{1, \dots, n\}$ of irreversible reactions. Its steady-state flux cone is $C = \{v \in \mathbb{R}^n : Sv = 0,\ v_l \ge 0 \text{ for all } l \in \mathrm{Irr}\}$. A vector $v \in C$ is a flux distribution, and $v_i$ is the flux through reaction $i$. A reaction $i$ is blocked if $v_i = 0$ for all $v \in C$, and otherwise it is unblocked.

Reactions $i$ and $j$ are fully coupled, written $i \backsim j$, if there exists $\lambda \ne 0$ such that $v_j = \lambda v_i$ for all $v \in C$. They are partially coupled, written $i \xleftrightarrow{=0} j$, if for all $v \in C$, $v_i = 0$ is equivalent to $v_j = 0$.

**Theorem.** For unblocked reactions $i, j$ of a metabolic network $(S, \mathrm{Irr})$, full coupling implies partial coupling: $i \backsim j \Rightarrow i \xleftrightarrow{=0} j$.

## Depends on

- [Fully Coupled](fully-coupled.md)
- [Partial Coupling](partial-coupling.md)

## Proof depends on

None.

## Expansion

If $v_j = \lambda v_i$ with $\lambda \ne 0$ for all $v \in C$, then $v_i = 0$ exactly when $v_j = 0$.

## Sources

- A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57, the remark after Definition 2, <https://doi.org/10.1186/1471-2105-13-57>, PMCID PMC3515416.
