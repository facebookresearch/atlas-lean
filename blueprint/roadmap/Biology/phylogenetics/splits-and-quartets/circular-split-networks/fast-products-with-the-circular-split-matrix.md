# Fast products with the circular split matrix

This page is about the cost of computing with the matrix that maps the split weights of a circular ordering to the distances that they induce. NeighborNet uses this matrix implicitly, without storing it, when it fits split weights.

**Setting.** Let $X$ be a set of $n$ taxa with an ordering $\theta = (x_1, \dots, x_n)$. A split $A|B$ is a bipartition of $X$ into non-empty parts; its split pseudometric is $\delta_{A|B}(i,j) = 1$ if $A|B$ separates $x_i$ and $x_j$ and $0$ otherwise. The splits compatible with $\theta$ are the $\binom n2$ interval splits

$$S_{pq} = \{x_p, \dots, x_q\} \mid X \setminus \{x_p, \dots, x_q\}, \qquad 1 < p \le q \le n.$$

$A$ is the $\binom n2 \times \binom n2$ 0/1 matrix whose rows are indexed by the pairs $i<j$ of taxa and whose columns are indexed by the interval splits $S$, with $A_{(ij), S} = \delta_S(i,j)$. So $A$ maps split weights $\lambda = (\lambda_S)$ to the circular metric $A\lambda = \sum_S \lambda_S\, \delta_S$. $A^{\mathsf T}$ is the transpose of $A$, $A^{-1}$ is its inverse, and $y$ is any vector with $\binom n2$ entries indexed by pairs.

**Theorem.** Although $A$ is dense, the products $A\lambda$, $A^{\mathsf T} y$ and $A^{-1} y$ can each be evaluated in $O(n^2)$ time, linear in the number of entries, by recursions over the interval structure.

## Sources

- D. Bryant, D. H. Huson, "NeighborNet: improved algorithms and implementation", Frontiers in Bioinformatics 3:1178600 (2023), Section 4.1.2, Eqs 3–13, <https://doi.org/10.3389/fbinf.2023.1178600>, PMCID PMC10548196.
