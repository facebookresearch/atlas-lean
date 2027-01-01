# NP-hardness of the family-free DCJ similarity

This page is about the complexity of the family-free DCJ similarity. This measure is the counterpart of the family-free DCJ distance and compares two genomes through pairwise gene similarities, not through gene families. The question is how hard it is to compute this similarity when the gene similarity graph is very sparse.

**Setting.** Genomes $A$ and $B$ are sets of linear or circular chromosomes over genes $\mathcal A$ and $\mathcal B$, with a normalized similarity $\sigma : \mathcal A \times \mathcal B \to [0,1]$. The *gene similarity graph* $GS_\sigma(A,B)$ is the bipartite graph on $\mathcal A \cup \mathcal B$ with an edge of weight $\sigma(a,b)$ whenever $\sigma(a,b) > 0$. The degree of a gene in $GS_\sigma(A,B)$ is the number of edges of that graph at the gene. A matching $M$ in it, with weight $w(M) = \sum_{e \in M}\sigma(e)$, induces *reduced genomes* $A^M, B^M$ in which each matched pair $e_i = (a, b)$ becomes one common gene $i$ and unmatched genes are deleted. The *weighted adjacency graph* $AG_\sigma(A^M, B^M)$ is the adjacency graph of $A^M$ and $B^M$ (vertices are the adjacencies and telomeres of the two reduced genomes, and an edge joins the two vertices of different genomes that contain the same gene extremity) in which both edges of gene $i$, the one for its tail extremity $i^t$ and the one for its head extremity $i^h$, inherit the weight $\sigma(e_i)$ of the matching edge. Its vertices have degree one or two, so its components are cycles and paths, and a path is odd or even according to its number of edges. For a component $C$, $|C|$ is its number of edges and $w(C) = \sum_{e \in C}\sigma(e)$ the sum of its edge weights. The *family-free DCJ similarity* of a matching is the normalized total weight of the components of $AG_\sigma(A^M, B^M)$,

$$s_\sigma(A^M, B^M) = \sum_{C \text{ a cycle}} \frac{w(C)}{|C|} + \sum_{C \text{ an odd path}} \frac{w(C)}{|C| + 1} + \sum_{C \text{ an even path}} \frac{w(C)}{|C| + 2},$$

and $\mathbb M$ is the set of maximal matchings of $GS_\sigma(A,B)$.

**Theorem.** The family-free DCJ similarity problem maximizes $s_\sigma$ over maximal matchings, $s_{\mathrm{FFDCJ}}(A, B) = \max_{M \in \mathbb M} s_\sigma(A^M, B^M)$; computing it is NP-hard under the same degree restriction as for the family-free DCJ distance, that is, even when every gene of $A$ has degree at most one and every gene of $B$ degree at most two in $GS_\sigma(A,B)$.

## Depends on

None.

## Proof depends on

- [Double-cut-and-join distance formula](../../double-cut-and-join-distance/dcj-distance.md)

## Sources

- F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, "On the family-free DCJ distance and similarity", *Algorithms for Molecular Biology* (2015), the section "The family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and Theorem 3. <https://doi.org/10.1186/s13015-015-0041-9> (PMC4391664)
