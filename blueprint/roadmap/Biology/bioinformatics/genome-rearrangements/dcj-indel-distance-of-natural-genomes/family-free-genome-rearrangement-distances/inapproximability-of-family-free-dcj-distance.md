# Inapproximability of family-free DCJ distance

This page is about approximation algorithms for the family-free DCJ distance. This distance compares two genomes through pairwise gene similarities, not through gene families. The question is how close to the optimum a polynomial-time algorithm can come.

**Setting.** Genomes $A$ and $B$ are sets of linear or circular chromosomes over genes $\mathcal A$ and $\mathcal B$, with a normalized similarity $\sigma : \mathcal A \times \mathcal B \to [0,1]$. The *gene similarity graph* $GS_\sigma(A,B)$ is the bipartite graph on $\mathcal A \cup \mathcal B$ with an edge of weight $\sigma(a,b)$ whenever $\sigma(a,b) > 0$. A matching $M$ in it, with $|M|$ edges and weight $w(M) = \sum_{e \in M}\sigma(e)$, induces *reduced genomes* $A^M, B^M$ in which each matched pair $e_i = (a, b)$ becomes one common gene $i$ and unmatched genes are deleted. The *weighted adjacency graph* $AG_\sigma(A^M, B^M)$ is the adjacency graph of $A^M$ and $B^M$ (vertices are the adjacencies and telomeres of the two reduced genomes, and an edge joins the two vertices of different genomes that contain the same gene extremity) in which both edges of gene $i$, the one for its tail extremity $i^t$ and the one for its head extremity $i^h$, inherit the weight $\sigma(e_i)$ of the matching edge; hence the total weight of $AG_\sigma(A^M, B^M)$ is $2w(M)$. Its vertices have degree one or two, so its components are cycles and paths, and a path is odd or even according to its number of edges. Each component $C$, with $|C|$ its number of edges and $w(C) = \sum_{e \in C}\sigma(e)$ the sum of its edge weights, contributes

$$d_\sigma(C) = \begin{cases} \frac{2|C| - w(C)}{2} - 1, & C \text{ a cycle},\\ \frac{2|C| - w(C) - 1}{2}, & C \text{ an odd path},\\ \frac{2|C| - w(C)}{2}, & C \text{ an even path},\end{cases}$$

and summing gives

$$d_\sigma(A^M, B^M) = d_{\mathrm{DCJ}}(A^M, B^M) + |M| - w(M),$$

with $d_{\mathrm{DCJ}}$ the [double-cut-and-join distance](../../double-cut-and-join-distance/dcj-distance.md) of the reduced genomes, the minimum number of DCJ operations that transform $A^M$ into $B^M$. Because the empty matching gives distance $0$, the *family-free DCJ distance* minimizes over the set $\mathbb M$ of maximal matchings of $GS_\sigma(A,B)$:

$$d_{\mathrm{FFDCJ}}(A, B) = \min_{M \in \mathbb M} d_\sigma(A^M, B^M).$$

An algorithm approximates $d_{\mathrm{FFDCJ}}$ within a factor $\rho \ge 1$ when, for every input, it returns a maximal matching $M$ with $d_\sigma(A^M, B^M) \le \rho\, d_{\mathrm{FFDCJ}}(A, B)$.

**Theorem.** For the family-free DCJ distance $d_{\mathrm{FFDCJ}}(A,B)$, no polynomial-time algorithm approximates it within a factor better than $1237/1236$ unless P = NP.

## Depends on

- [Double-cut-and-join distance formula](../../double-cut-and-join-distance/dcj-distance.md)

## Proof depends on

- [APX-hardness of family-free DCJ distance](apx-hardness-of-family-free-dcj-distance.md)

## Expansion

The result follows from the approximation-preserving (AP) reduction of [APX-hardness of family-free DCJ distance](apx-hardness-of-family-free-dcj-distance.md). That reduction starts from the exemplar DCJ distance problem in which each gene family occurs once in one genome and at most twice in the other, itself hard to approximate within $1237/1236 - \epsilon$.

## Sources

- F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, "On the family-free DCJ distance and similarity", *Algorithms for Molecular Biology* (2015), Corollary 2. <https://doi.org/10.1186/s13015-015-0041-9> (PMC4391664)
