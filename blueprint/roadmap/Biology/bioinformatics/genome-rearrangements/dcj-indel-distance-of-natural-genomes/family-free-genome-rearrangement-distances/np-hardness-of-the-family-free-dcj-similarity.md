# NP-hardness of the family-free DCJ similarity

This page concerns the family-free DCJ similarity, a counterpart of the family-free DCJ distance that sums normalized component weights of the weighted adjacency graph. The page asks how hard this similarity is to compute over maximal matchings when the gene similarity graph has small degrees.

**Setting.** Genomes $A$ and $B$ are sets of linear or circular chromosomes over genes $\mathcal A$ and $\mathcal B$, with a normalized similarity $\sigma : \mathcal A \times \mathcal B \to [0,1]$. The *gene similarity graph* $GS_\sigma(A,B)$ is the bipartite graph on $\mathcal A \cup \mathcal B$ with an edge of weight $\sigma(a,b)$ whenever $\sigma(a,b) > 0$. A matching $M$ in it, with weight $w(M) = \sum_{e \in M}\sigma(e)$, induces *reduced genomes* $A^M, B^M$ in which each matched pair $e_i = (a, b)$ becomes one common gene $i$ and unmatched genes are deleted. The *weighted adjacency graph* $AG_\sigma(A^M, B^M)$ is the adjacency graph of $A^M$ and $B^M$ (vertices are the adjacencies and telomeres of the two reduced genomes, and an edge joins the two vertices of different genomes that contain the same gene extremity) in which both edges of gene $i$, the one for its tail extremity $i^t$ and the one for its head extremity $i^h$, inherit the weight $\sigma(e_i)$ of the matching edge; hence the total weight of $AG_\sigma(A^M, B^M)$ is $2w(M)$. Each component $C$ of $AG_\sigma(A^M, B^M)$ is a cycle, an odd path or an even path, with $|C|$ its number of edges and $w(C) = \sum_{e \in C}\sigma(e)$ the sum of its edge weights. Let $\mathbb M$ be the set of maximal matchings in $GS_\sigma(A,B)$. The *family-free DCJ similarity* of a matching is the normalized total weight of the components of $AG_\sigma(A^M, B^M)$,

$$s_\sigma(A^M, B^M) = \sum_{C \text{ a cycle}} \frac{w(C)}{|C|} + \sum_{C \text{ an odd path}} \frac{w(C)}{|C| + 1} + \sum_{C \text{ an even path}} \frac{w(C)}{|C| + 2},$$

and $s_{\mathrm{FFDCJ}}(A, B) = \max_{M \in \mathbb M} s_\sigma(A^M, B^M)$ over maximal matchings.

**Theorem.** Restrict $GS_\sigma(A,B)$ so that every gene of $A$ has degree at most one and every gene of $B$ degree at most two. Then for the family-free DCJ similarity $s_{\mathrm{FFDCJ}}(A,B)$, computing it is NP-hard under the same degree restriction.

## Depends on

None.

## Proof depends on

- [Double-cut-and-join distance formula](../../double-cut-and-join-distance/dcj-distance.md)

## Sources

- F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, "On the family-free DCJ distance and similarity", *Algorithms for Molecular Biology* (2015), Theorem 3. <https://doi.org/10.1186/s13015-015-0041-9> (PMC4391664)
