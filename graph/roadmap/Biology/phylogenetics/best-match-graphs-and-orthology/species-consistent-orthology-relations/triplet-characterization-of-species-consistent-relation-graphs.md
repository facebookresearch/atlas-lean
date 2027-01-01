# Triplet characterization of species-consistent relation graphs

**Setting.** Let $\Gamma$ be a finite nonempty gene family and $s:\Gamma \to \Sigma$ a map into a finite species set. A species tree $S$ is rooted with leaf set $\Sigma$. A *DS-tree* for $\Gamma$ is a rooted tree $G$ with leaf set $\Gamma$ whose internal nodes are labelled $\mathrm{Spec}$ (speciation) or $\mathrm{Dup}$ (duplication). Trees are represented by their clusters of descendant leaves, with unary nodes suppressed. The LCA-mapping sends a leaf $g$ to $s(g)$ and an internal node $v$ with cluster $C$ to $s_G(v) = \mathrm{lca}_S\{s(g) : g \in C\}$. Two distinct genes $x,y$ are *orthologous* in $G$ if $\mathrm{lca}_G(x,y)$ is a speciation and *paralogous* otherwise; $O(G)$ and $P(G)$ denote these sets of pairs.

**Definition 1 (S-consistency).** A speciation node $v$ of $G$ is $S$-consistent if for any two distinct children $v_1,v_2$ of $v$, the nodes $s_G(v_1)$ and $s_G(v_2)$ have disjoint clusters in $S$ (neither is an ancestor of or equal to the other). $G$ is $S$-consistent if all its speciation nodes are.

**Relation graphs.** A relation graph $R$ is a simple graph on $\Gamma$ in which genes of the same species are never adjacent. A DS-tree $G$ satisfies $R$ if its orthologous pairs are exactly the edges of $R$ and its paralogous pairs are exactly the non-edges. The graph is *satisfiable* if some DS-tree satisfies it, and *$S$-consistent* if some $S$-consistent DS-tree does. A species tree displays the triplet $ab|c$ if some cluster contains $a,b$ but not $c$. Define the set of species triplets induced by paths on three vertices

$$P_3(R) = \{\, s(x)s(y)|s(z) \;:\; zx, zy \in E(R),\ xy \notin E(R),\ s(x) \ne s(y) \,\}.$$

**Theorem 1.** $R$ is satisfiable iff $R$ is $P_4$-free, i.e. no four vertices induce a path with three edges.

**Lemma 1.** If $S$ is binary and $G$ is an $S$-consistent DS-tree, there is a binary $S$-consistent DS-tree $G'$ with $O(G') = O(G)$ and $P(G') = P(G)$.

**Theorem 2.** Let $R$ be a satisfiable relation graph and $S$ a species tree. Then $R$ is $S$-consistent iff $S$ displays every triplet of $P_3(R)$.

## Sources

- M. Lafond, R. Dondi, N. El-Mabrouk, "The link between orthology relations and gene trees: a correction perspective", Algorithms for Molecular Biology 11 (2016) 4, Definitions 1–2, Theorem 1 (restated from earlier work), Lemmas 1–2, Theorem 2, <https://doi.org/10.1186/s13015-016-0067-7>, PMCID PMC4833969.
