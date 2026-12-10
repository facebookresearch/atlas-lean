# Satisfiability of relation graphs as P4-freeness

Which graphs of orthology and paralogy relations on a gene family can come from some event-labelled gene tree? This page answers that question with a condition on the induced subgraphs of the graph.

**Setting.** A gene family is a set $\Gamma$ of genes with a species map $s:\Gamma \to \Sigma$. A *DS-tree* for $\Gamma$ is a rooted tree $G$ with leaf set $\Gamma$ whose internal nodes are labelled $\mathrm{Spec}$ (speciation) or $\mathrm{Dup}$ (duplication). Write $\mathrm{lca}_G(x,y)$ for the lowest common ancestor of $x$ and $y$ in $G$. Two genes $x,y$ are *orthologous* in $G$ if $\mathrm{lca}_G(x,y)$ is a speciation and *paralogous* otherwise. $O(G)$ and $P(G)$ denote these sets of pairs.

**Relation graphs.** A relation graph $R$ on vertex set $\Gamma$ has an edge $xy$ for each orthologous pair and a non-edge for each paralogous pair. Genes of the same species are never adjacent ($s(x) = s(y)$ implies $xy \notin E(R)$). The relation graph $R(G)$ of a DS-tree $G$ has vertex set $\Gamma$ and edge set $O(G)$. $R$ is *satisfiable* if $R = R(G)$ for some DS-tree $G$. $P_4$ is the path on four vertices with three edges, and $R$ is *$P_4$-free* if no four of its vertices induce a $P_4$.

**Theorem.** Let $R$ be a relation graph. Then $R$ is satisfiable iff $R$ is $P_4$-free, i.e. no four vertices induce a path with three edges.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Lafond, R. Dondi, N. El-Mabrouk, "The link between orthology relations and gene trees: a correction perspective", Algorithms for Molecular Biology 11 (2016) 4, Theorem 1 (restated from earlier work), <https://doi.org/10.1186/s13015-016-0067-7>, PMCID PMC4833969.
