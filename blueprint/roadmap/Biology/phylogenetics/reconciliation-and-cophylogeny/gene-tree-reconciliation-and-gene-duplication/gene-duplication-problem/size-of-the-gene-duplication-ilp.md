# Size of the gene duplication ILP

This page counts the variables and constraints of the integer linear program for the gene duplication problem. The counts are given in terms of the number of gene trees, taxa and distinct rooted triples of the input.

**Setting.** All trees are rooted and full binary. $\mathcal G$ is a set of $k$ gene trees whose genes are identified with taxa. $X$ is the set of all taxa, with $n = |X|$. A rooted triple $xy|z$ on three leaves is displayed by a tree $T$ if $\mathrm{LCA}_T(x,y)$ lies strictly below $\mathrm{LCA}_T(x,z)$. $m$ is the number of distinct rooted triples displayed by the gene trees in $\mathcal G$. For a node $g$ of $G \in \mathcal G$, $\mathrm{Trip}_G(g)$ is the set of rooted triples displayed by $G$ whose three leaves have least common ancestor $g$. The node $g$ is **triple-inconsistent** with a species tree $S$ if some triple of $\mathrm{Trip}_G(g)$ is not displayed by $S$.

**The program.** Encode a candidate species tree by a 0/1 matrix $M$ with a row per taxon and $2n-1$ columns, column $p$ representing the cluster $\{a : M(a,p) = 1\}$, with linear constraints forcing the trivial clusters, pairwise compatibility and distinct columns. For every three taxa $\{a,b,c\}$ occurring together in some gene tree, binary **triple variables** $T(a,b,c,xyz)$ with $xyz \in \{011, 101, 110\}$ indicate that the encoded tree displays $bc|a$, $ac|b$, $ab|c$ respectively. They are enforced for every column $p$ by $T(a,b,c,011) \ge -M(a,p) + M(b,p) + M(c,p) - 1$, $T(a,b,c,101) \ge M(a,p) - M(b,p) + M(c,p) - 1$, $T(a,b,c,110) \ge M(a,p) + M(b,p) - M(c,p) - 1$, and $T(a,b,c,011) + T(a,b,c,101) + T(a,b,c,110) = 1$. For each internal gene-tree node $g$, a binary **duplication variable** $D(g)$ satisfies the **duplication constraints** $D(g) \ge 1 - T(a,b,c,xyz)$ for each triple of $\mathrm{Trip}_G(g)$ used, where $T(a,b,c,xyz)$ is the variable for the topology of that triple.

**Theorem.** With $k$ gene trees, $n$ taxa and $m$ distinct triples, the program has $O(m)$ triple variables with $O(nm)$ constraints and $O(kn)$ duplication variables. Since $O(n)$ triples of $\mathrm{Trip}_G(g)$ per node $g$ suffice to detect whether $g$ is triple-inconsistent, the program needs only $O(kn^2)$ duplication constraints.

## Depends on

- [Triple-inconsistency of a node from O(n) triples](triple-inconsistency-of-a-node-from-o-n-triples.md)

## Proof depends on

- [Triple-inconsistency of a node from O(n) triples](triple-inconsistency-of-a-node-from-o-n-triples.md)
- [Gene duplication ILP finds optimal cost and tree](gene-duplication-ilp-finds-optimal-cost-and-tree.md)

## Sources

- W.-C. Chang, G. J. Burleigh, D. F. Fernández-Baca, O. Eulenstein, "An ILP solution for the gene duplication problem", BMC Bioinformatics 12 (Suppl 1): S14 (2011), Methods, section "An ILP solution for the T-Inconsistency problem", paragraphs "Variables T(a, b, c, xyz)" and "Variables D(g)", <https://doi.org/10.1186/1471-2105-12-s1-s14>, PMCID PMC3044268.
