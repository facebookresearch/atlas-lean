# DCJ-indel distance of canonical genomes

This page looks at the DCJ-indel distance of two singular genomes that have no exclusive markers, called canonical genomes. It asks what the indel-potential and the distance become in this case.

**Setting.** A genome is a set of linear or circular chromosomes over oriented markers. For genomes $A, B$ let $\mathcal{G}$ be the set of common markers (markers occurring in both genomes) and $\mathcal{U}$ the exclusive markers (markers occurring in only one); the genomes are *singular* if every common marker occurs once in each. Singular genomes with no exclusive markers are *canonical*. The DCJ-indel distance $d_{\mathrm{DCJ}}^{\mathrm{id}}(A,B)$ is the minimum number of double-cut-and-join operations and indels (insertion or deletion of a contiguous block of exclusive markers) transforming $A$ into $B$.

**Relational diagram.** $R(A,B)$ has a vertex for each extremity of each marker occurrence, adjacency edges for adjacencies of $A$ and of $B$, extremity edges joining the same extremity of a common marker in $A$ and $B$, and an indel edge joining the two extremities of each maximal block of exclusive markers. Its components are cycles and paths ($AA$-, $BB$- or $AB$-paths, by the genomes of their endpoints). A *run* of a component $C$ is a maximal subpath whose first and last edges are indel edges and whose indel edges all belong to the same genome; let $\Lambda(C)$ be the number of runs. The *indel-potential* is

$$\lambda(C) = \begin{cases} 0, & \Lambda(C) = 0,\\ \big\lceil (\Lambda(C)+1)/2 \big\rceil, & \Lambda(C) \ge 1.\end{cases}$$

**Theorem.** Let $A, B$ be canonical genomes, let $c$ be the number of $AB$-cycles (cycles with at least two extremity edges) and $i$ the number of $AB$-paths of $R(A,B)$. With no exclusive markers, $\lambda \equiv 0$ and $d_{\mathrm{DCJ}}^{\mathrm{id}}(A,B) = |\mathcal{G}| - c - i/2$, the classical DCJ distance.

## Depends on

- [Double-cut-and-join distance formula](../double-cut-and-join-distance/dcj-distance.md)

## Proof depends on

- [DCJ-indel upper bound for singular genomes](dcj-indel-upper-bound-for-singular-genomes.md)
- [Double-cut-and-join distance formula](../double-cut-and-join-distance/dcj-distance.md)

## Sources

- L. Bohnenkämper, M. D. V. Braga, D. Doerr, J. Stoye, "Computing the rearrangement distance of natural genomes", Journal of Computational Biology 28 (2021), Section 5.1, <https://doi.org/10.1089/cmb.2020.0434>, PMCID PMC8082732.
