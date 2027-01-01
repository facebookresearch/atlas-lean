# Full constraint graphs: satisfiable iff P4-free

This page considers a gene family where every pair of genes is declared orthologous or paralogous. It asks which of these full sets of constraints can be produced by some gene tree whose internal nodes are labeled as duplications or speciations.

**Setting.** Let $\mathcal{G}$ be a gene family, each gene $x$ in a species $s(x)$. A **DS-tree** is a rooted tree with leaf set $\mathcal{G}$ whose internal nodes are labeled $\mathrm{Dup}$ (duplication) or $\mathrm{Spec}$ (speciation). Two genes are **orthologous** with respect to a DS-tree $G$ if their lowest common ancestor $\mathrm{lca}_G(x, y)$ is a speciation node and **paralogous** if it is a duplication node.

A **constraint graph** $R = (V, E, U)$ has vertex set $V = \mathcal{G}$, orthology edges $E$, unknown edges $U$, and paralogy non-edges (all pairs in neither set); genes of the same species are always paralogy non-edges. A DS-tree **satisfies** $R$ if every pair in $E$ is orthologous and every paralogy non-edge is paralogous; pairs in $U$ are unconstrained. $R$ is **satisfiable** if some DS-tree satisfies it. $R$ is **full** if $U = \emptyset$. A full constraint graph is then the ordinary graph $(V, E)$.

Four vertices $a, b, c, d$ **induce a path on four vertices** ($P_4$) if $ab$, $bc$, $cd$ are edges and $ac$, $bd$, $ad$ are not. A graph is **$P_4$-free**, or a **cograph**, if no four of its vertices induce a $P_4$.

**Theorem.** A full constraint graph is satisfiable if and only if it is $P_4$-free (a cograph), that is, no four vertices induce a path on four vertices.

## Sources

- M. Lafond, N. El-Mabrouk, "Orthology and paralogy constraints: satisfiability and consistency", BMC Genomics 15(Suppl 6) (2014) S12, Definitions 2–3, Theorem 2 (credited there to [17]), <https://doi.org/10.1186/1471-2164-15-s6-s12> (PMC4240720).
