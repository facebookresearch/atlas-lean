# TREE-QMC runs in O(n^3 k) time when balanced

This page concerns the running time of TREE-QMC. This divide-and-conquer method builds a normalized quartet graph for each subproblem directly from $k$ gene trees on $n$ species and then cuts it. The page treats the idealized case where every split of a subproblem is perfectly balanced.

**Quartet graph.** Let $\mathcal T$ be a set of $k$ unrooted gene trees on $n$ species. A quartet $A,B|C,D$ is displayed by a tree if its restriction to those four leaves has that topology. $w_{\mathcal T}(q)$ is the number of gene trees displaying $q$. For a taxon set $\mathcal X$ (a subproblem), the *quartet graph* consists of two complete weighted graphs $\mathcal B$ (bad edges) and $\mathcal G$ (good edges) on vertices in bijection with $\mathcal X$. Each quartet $A,B|C,D$ adds its weight to the bad edges $(A,B), (C,D)$ joining siblings and to the four good edges $(A,C), (A,D), (B,C), (B,D)$. A bipartition of $\mathcal X$ is chosen as a cut $\mathcal C$ maximizing

$$\sum_{(X,Y) \in \mathcal C} \bigl(\mathcal G[X,Y] - \alpha\, \mathcal B[X,Y]\bigr),$$

where $\mathcal G[X,Y]$ and $\mathcal B[X,Y]$ are the edge weights between $X$ and $Y$, and $\alpha > 0$ is tuned by binary search. Recursing on both sides, with each side gaining an *artificial taxon* standing for the other, yields the species tree.

**Normalization.** An artificial taxon $M$ represents a set of species, and a quartet on taxa $M, N, O, P$ is weighted by

$$f(M,N|O,P) = \sum_{m \in M,\, n \in N,\, o \in O,\, p \in P} I(m)I(n)I(o)I(p)\, w_{\mathcal T}(m,n|o,p),$$

with species importance values $I$ summing to one within each taxon. The *whole method* is this recursion, in which the normalized quartet graph of each subproblem is computed directly from the gene trees and then cut. The *subproblem decomposition* is *perfectly balanced* when every chosen bipartition splits the taxa of its subproblem into two sides of equal size.

**Theorem.** With a perfectly balanced subproblem decomposition the whole method runs in $O(n^3 k)$ time.

## Depends on

- [Resolution of a taxon set induced by a tree](../../quartet-support-and-determination-of-trees-by-qu/induces.md)

## Proof depends on

- [Direct normalized quartet graph construction](direct-normalized-quartet-graph-construction.md)

## Expansion

Graph construction dominates the cost of each subproblem, so the direct construction controls the overall running time.

## Sources

- Y. Han and E. K. Molloy, "Improving quartet graph construction for scalable and accurate species tree estimation from gene trees", *Genome Research* (2023), section "TREE-QMC: efficient quartet graph construction" and Theorem 3 of its Supplemental Materials. <https://doi.org/10.1101/gr.277629.122> (PMC10538498)
