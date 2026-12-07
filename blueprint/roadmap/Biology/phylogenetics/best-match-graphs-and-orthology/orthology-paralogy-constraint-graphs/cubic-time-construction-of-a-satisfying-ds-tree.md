# Cubic-time construction of a satisfying DS-tree

This page concerns a recursive algorithm that takes partial orthology and paralogy constraints on a gene family and tries to build a gene tree with duplication and speciation nodes that produces them. It asks what the algorithm outputs and how long it takes.

**Setting.** Let $\mathcal{G}$ be a gene family, each gene $x$ in a species $s(x)$. A **DS-tree** is a rooted tree with leaf set $\mathcal{G}$ whose internal nodes are labeled $\mathrm{Dup}$ (duplication) or $\mathrm{Spec}$ (speciation). Two genes are **orthologous** with respect to a DS-tree $G$ if their lowest common ancestor $\mathrm{lca}_G(x, y)$ is a speciation node and **paralogous** if it is a duplication node.

A **constraint graph** $R = (V, E, U)$ has vertex set $V = \mathcal{G}$, orthology edges $E$, unknown edges $U$, and paralogy non-edges (all pairs in neither set); genes of the same species are always paralogy non-edges. A DS-tree **satisfies** $R$ if every pair in $E$ is orthologous and every paralogy non-edge is paralogous; pairs in $U$ are unconstrained. For $F \subseteq U$ the **realization** $R(F) = (V, E \cup F, \emptyset)$ declares $F$ orthologous and $U \setminus F$ paralogous; $R(\emptyset)$ and $R(U)$ are the empty and full realizations, and $\overline{R(U)}$ is the complement graph of $R(U)$, whose edges are the pairs of distinct genes not in $E \cup U$. For a part $C \subseteq V$, the algorithm works on the induced constraint graph $R[C]$, made of the pairs of $E$ and of $U$ with both ends in $C$.

**Algorithm (BuildDSTree).** Recursively split on the components of $R(\emptyset)$ (creating a $\mathrm{Dup}$ node) or, failing that, of $\overline{R(U)}$ (creating a $\mathrm{Spec}$ node), stopping at single genes (a one-gene graph is satisfied by the one-leaf DS-tree) and reporting unsatisfiability when a part with at least two genes has both graphs connected.

**Theorem.** Let BuildDSTree run on a constraint graph $R = (V, E, U)$ with $V = \mathcal{G}$. This builds a satisfying DS-tree or certifies none exists in $O(n^3)$ time for $n = |\mathcal{G}|$.

## Expansion

Choosing all unknowns paralogous makes the orthology graph as disconnected as possible, and choosing them all orthologous does the same for its complement, so these two extreme realizations are the only ones to test at each level.

## Sources

- M. Lafond, N. El-Mabrouk, "Orthology and paralogy constraints: satisfiability and consistency", BMC Genomics 15(Suppl 6) (2014) S12, algorithm BuildDSTree and its running-time analysis (section "Satisfiability of a constraint graph"), <https://doi.org/10.1186/1471-2164-15-s6-s12> (PMC4240720).
