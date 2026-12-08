# Transitivity of directional coupling

This page concerns directional coupling between unblocked reactions of a metabolic network. It asks whether two directional couplings that share a middle reaction give a directional coupling between the outer reactions.

A metabolic network $(S, \mathrm{Irr})$ consists of an $m \times n$ stoichiometric matrix $S$, with $m$ internal metabolites (rows) and $n$ reactions (columns), and a set $\mathrm{Irr} \subseteq \{1, \dots, n\}$ of irreversible reactions. Its steady-state flux cone is $C = \{v \in \mathbb{R}^n : Sv = 0,\ v_l \ge 0 \text{ for all } l \in \mathrm{Irr}\}$. A vector $v \in C$ is a flux distribution, and $v_i$ is the flux through reaction $i$. A reaction $i$ is blocked if $v_i = 0$ for all $v \in C$, and otherwise it is unblocked.

Reaction $i$ is directionally coupled to reaction $j$, written $i \xrightarrow{=0} j$, if for all $v \in C$, $v_i = 0$ implies $v_j = 0$.

**Theorem.** For unblocked reactions $i, j, k$ of a metabolic network $(S, \mathrm{Irr})$, directional coupling is transitive: $i \xrightarrow{=0} j$ and $j \xrightarrow{=0} k$ imply $i \xrightarrow{=0} k$.

## Depends on

- [Directional Coupling](directional-coupling.md)

## Proof depends on

None.

## Expansion

For each $v \in C$, the proof composes the two implications $v_i = 0 \Rightarrow v_j = 0 \Rightarrow v_k = 0$.

## Sources

- A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57, the remark after Observation 5 and Table 2, <https://doi.org/10.1186/1471-2105-13-57>, PMCID PMC3515416.
