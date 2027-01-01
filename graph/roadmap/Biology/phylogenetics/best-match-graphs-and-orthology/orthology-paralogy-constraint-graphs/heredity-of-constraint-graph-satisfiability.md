# Heredity of constraint graph satisfiability

This page asks how the satisfiability of a partial set of orthology and paralogy constraints on a gene family relates to the satisfiability of the same constraints restricted to subsets of the genes.

**Setting.** Let $\mathcal{G}$ be a gene family, each gene $x$ in a species $s(x)$. A **DS-tree** is a rooted tree with leaf set $\mathcal{G}$ whose internal nodes are labeled $\mathrm{Dup}$ (duplication) or $\mathrm{Spec}$ (speciation). Two genes are **orthologous** with respect to a DS-tree $G$ if their lowest common ancestor $\mathrm{lca}_G(x, y)$ is a speciation node and **paralogous** if it is a duplication node.

A **constraint graph** $R = (V, E, U)$ has vertex set $V = \mathcal{G}$, orthology edges $E$, unknown edges $U$, and paralogy non-edges (all pairs in neither set); genes of the same species are always paralogy non-edges. A DS-tree **satisfies** $R$ if every pair in $E$ is orthologous and every paralogy non-edge is paralogous; pairs in $U$ are unconstrained. $R$ is **satisfiable** if some DS-tree (with leaf set $V$) satisfies it.

For $X \subseteq V$, the **induced constraint graph** is $R[X] = (X, E(X), U(X))$, where $E(X)$ and $U(X)$ are the pairs of $E$ and of $U$ with both ends in $X$.

**Lemma.** Let $R = (V, E, U)$ be a constraint graph. $R$ is satisfiable if and only if $R[X]$ is satisfiable for every $X \subseteq V$.

## Sources

- M. Lafond, N. El-Mabrouk, "Orthology and paralogy constraints: satisfiability and consistency", BMC Genomics 15(Suppl 6) (2014) S12, Definitions 2–3, Lemma 3 (credited there to [21]), <https://doi.org/10.1186/1471-2164-15-s6-s12> (PMC4240720).
