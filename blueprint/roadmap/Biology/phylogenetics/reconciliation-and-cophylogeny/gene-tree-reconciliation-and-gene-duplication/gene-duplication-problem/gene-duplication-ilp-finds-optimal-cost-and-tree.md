# Gene duplication ILP finds optimal cost and tree

This page is about an integer linear program (ILP) for the gene duplication problem. That problem asks for a species tree that implies the fewest gene duplications across a collection of gene trees. The page answers what the optimum of the program computes.

**Gene trees, duplications and triples.** All trees are rooted and full binary. $\mathcal G$ is a finite set of gene trees. Each gene is identified with the taxon it was sampled from, and $X$ is the set of all taxa, with $|X| = n$. For a node $g$ of a tree $T$, $T(g)$ is the subtree below $g$ and $L(T(g))$ is its leaf set. For a species tree $S$ on $X$, a gene node $g$ of $G \in \mathcal G$ is mapped to $\mathrm{LCA}_S(L(G(g)))$, and $g$ is a **duplication** if it is mapped to the same node as one of its children. $\mathrm{Dup}(G,S)$ is the number of duplications of $G$, $\mathrm{Dup}(\mathcal G, S) = \sum_{G \in \mathcal G} \mathrm{Dup}(G,S)$, and $\mathrm{Dup}(\mathcal G)$ is the minimum of $\mathrm{Dup}(\mathcal G, S)$ over all species trees $S$ on $X$. An **optimal species tree** is a species tree $S^*$ with $\mathrm{Dup}(\mathcal G, S^*) = \mathrm{Dup}(\mathcal G)$. A rooted triple $xy|z$ on three leaves is displayed by a tree $T$ if $\mathrm{LCA}_T(x,y)$ lies strictly below $\mathrm{LCA}_T(x,z)$. $\mathrm{Trip}_G(g)$ is the set of rooted triples displayed by $G$ whose three leaves have least common ancestor $g$. The node $g$ is **triple-inconsistent** with $S$ if some triple of $\mathrm{Trip}_G(g)$ is not displayed by $S$. $\mathrm{Tin}(G,S)$ is the number of triple-inconsistent nodes of $G$, $\mathrm{Tin}(\mathcal G,S) = \sum_{G \in \mathcal G} \mathrm{Tin}(G,S)$, and $\mathrm{Tin}(\mathcal G)$ is the minimum of $\mathrm{Tin}(\mathcal G,S)$ over all species trees $S$ on $X$.

**Cluster encoding of species trees.** For a finite taxon set $X$ with $|X| = n$, a family $H$ of non-empty subsets of $X$ is a **binary hierarchy** if (i) $X \in H$ and $\{x\} \in H$ for every $x \in X$, (ii) any $A, B \in H$ are compatible, $A \cap B \in \{A, B, \emptyset\}$, and (iii) $|H| = 2n - 1$. A set $H$ is the cluster set of a rooted binary tree on $X$ if and only if $H$ is a binary hierarchy. Encode a candidate species tree by a 0/1 matrix $M$ with a row per taxon and $2n-1$ columns, column $p$ representing the cluster $\{a : M(a,p) = 1\}$, with linear constraints forcing the trivial clusters, pairwise compatibility and distinct columns.

**Triple and duplication variables.** For every three taxa $\{a,b,c\}$ occurring together in some gene tree, binary variables $T(a,b,c,xyz)$ with $xyz \in \{011, 101, 110\}$ indicate that the encoded tree displays $bc|a$, $ac|b$, $ab|c$ respectively, enforced for every column $p$ by

$$T(a,b,c,011) \ge -M(a,p) + M(b,p) + M(c,p) - 1,$$

$$T(a,b,c,101) \ge M(a,p) - M(b,p) + M(c,p) - 1,$$

$$T(a,b,c,110) \ge M(a,p) + M(b,p) - M(c,p) - 1,$$

and $T(a,b,c,011) + T(a,b,c,101) + T(a,b,c,110) = 1$. For each internal gene-tree node $g$, a binary $D(g)$ satisfies $D(g) \ge 1 - T(a,b,c,xyz)$ for each triple of $\mathrm{Trip}_G(g)$, where $T(a,b,c,xyz)$ is the variable for the topology of that triple. The sum $\sum_g D(g)$ runs over all internal nodes $g$ of the gene trees in $\mathcal G$.

**Theorem.** Minimizing $\sum_g D(g)$ subject to these constraints returns $\mathrm{Tin}(\mathcal G) = \mathrm{Dup}(\mathcal G)$, and the optimal $M$ encodes an optimal species tree.

## Depends on

- [Gene duplications as rooted-triple inconsistencies](gene-duplications-as-rooted-triple-inconsistencies.md)
- [Binary hierarchy on a finite set](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/is-binary-hierarchy.md)
- [Cluster system displaying a triplet](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)

## Proof depends on

- [Gene duplications as rooted-triple inconsistencies](gene-duplications-as-rooted-triple-inconsistencies.md)
- [Binary hierarchy on a finite set](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/is-binary-hierarchy.md)
- [Cluster system displaying a triplet](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)
- [Number of members of a binary hierarchy](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/card-add-one.md)

## Expansion

A triple $ab|c$ is displayed exactly when some cluster contains $a, b$ but not $c$. Each column inequality forces the corresponding $T$ to 1 when column $p$ is such a cluster, and the equality picks exactly one resolution. A node is counted ($D(g) = 1$) as soon as one of its triples is unresolved the gene-tree way, which by the equivalence theorem is exactly when $g$ is a duplication. The GD problem is NP-hard, so the ILP gives exact optima only on moderate instances (reported up to 14 taxa with 1,000 gene trees).

## Sources

- W.-C. Chang, G. J. Burleigh, D. F. Fernández-Baca, O. Eulenstein, "An ILP solution for the gene duplication problem", BMC Bioinformatics 12 (Suppl 1): S14 (2011), Methods, section "An ILP solution for the T-Inconsistency problem", T-Inconsistency objective, <https://doi.org/10.1186/1471-2105-12-s1-s14>, PMCID PMC3044268.
