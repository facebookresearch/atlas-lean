# Cluster reduction adds hybridization numbers

This page concerns two rooted binary phylogenetic trees that share a cluster of leaves. It asks how the hybridization number of the two trees relates to the hybridization numbers of the two smaller problems obtained by splitting the trees at that cluster.

**Definitions.** A rooted binary phylogenetic $X$-tree has leaf set $X$, a root of degree two and all other internal vertices of degree three. A hybridization network $\mathcal H$ on $X$ is a rooted acyclic digraph with leaf set $X$. Its vertices of in-degree at least two are hybridization vertices, and its hybridization number $h(\mathcal H)$ is the number of hybridization vertices. A network displays a tree if the tree can be obtained from the network by deleting a subset of its edges, together with any resulting isolated vertices, and suppressing any degree-two vertex. For two rooted binary $X$-trees $S, T$, $h(S,T)$ is the minimum of $h(\mathcal H)$ over networks displaying both. A cluster of a tree is a subset of $X$ that contains precisely the leaves descending from some vertex of the tree. A cluster $A$ is common to $S$ and $T$ if it is a cluster of both, and it is minimal if no common cluster with at least two leaves lies strictly inside it. $|A|$ is the number of leaves in $A$.

**Theorem.** *Cluster reduction.* If $A$ is a minimal cluster with $|A| \ge 2$ common to $S$ and $T$, let $S_1, T_1$ be the subtrees on $A$ and $S_2, T_2$ the trees obtained by replacing them by a single leaf; then $h(S,T) = h(S_1,T_1) + h(S_2,T_2)$, whatever the two topologies on $A$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. On a grass (*Poaceae*) data set of 15 pairs of gene trees, the algorithm found the hybridization number of all but three pairs within two days; for the *phyB*/*ITS* pair (30 taxa, hybridization number 8) it took about 19 seconds, while a search without the three reductions was still running after one week (Bordewich–Linz–St John–Semple, Section 3 and Table 2).

## Sources

- M. Bordewich, S. Linz, K. St John, C. Semple, "A reduction algorithm for computing the hybridization number of two trees", Evolutionary Bioinformatics Online 3:86–98 (2007), Section 2.1 (Cluster reduction), Section 3 (the grass data set, Table 2), PMCID PMC2684132.
