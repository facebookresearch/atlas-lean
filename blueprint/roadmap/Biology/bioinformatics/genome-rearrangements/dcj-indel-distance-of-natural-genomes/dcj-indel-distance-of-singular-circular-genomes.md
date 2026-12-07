# DCJ-indel distance of singular circular genomes

This page answers how many double-cut-and-join operations and indels are needed to transform one singular genome into another when all chromosomes are circular. In that case the relational diagram of the two genomes has only cycles.

**Setting.** A genome is a set of linear or circular chromosomes over oriented markers. For genomes $A, B$ let $\mathcal{G}$ be the set of common markers (markers occurring in both genomes) and $\mathcal{U}$ the exclusive markers (markers occurring in only one); the genomes are *singular* if every common marker occurs once in each. The DCJ-indel distance $d_{\mathrm{DCJ}}^{\mathrm{id}}(A,B)$ is the minimum number of double-cut-and-join operations and indels (insertion or deletion of a contiguous block of exclusive markers) transforming $A$ into $B$.

**Relational diagram.** $R(A,B)$ has a vertex for each extremity of each marker occurrence, adjacency edges for adjacencies of $A$ and of $B$, extremity edges joining the same extremity of a common marker in $A$ and $B$, and an indel edge joining the two extremities of each maximal block of exclusive markers. Its components are cycles and paths ($AA$-, $BB$- or $AB$-paths, by the genomes of their endpoints). A *run* of a component $C$ is a maximal subpath whose first and last edges are indel edges and whose indel edges all belong to the same genome; let $\Lambda(C)$ be the number of runs. The *indel-potential* is

$$\lambda(C) = \begin{cases} 0, & \Lambda(C) = 0,\\ \big\lceil (\Lambda(C)+1)/2 \big\rceil, & \Lambda(C) \ge 1.\end{cases}$$

**Theorem.** Let $A, B$ be singular genomes whose chromosomes are all circular, let $c$ be the number of $AB$-cycles (cycles with at least two extremity edges; circular singletons, cycles made only of indel and adjacency edges of one genome, are not counted) of $R(A,B)$, and let the sum run over all components $C$ of $R(A,B)$. Then $d_{\mathrm{DCJ}}^{\mathrm{id}}(A,B) = |\mathcal{G}| - c + \sum_C \lambda(C)$, so the bound of [DCJ-indel upper bound for singular genomes](dcj-indel-upper-bound-for-singular-genomes.md) is tight.

## Depends on

None.

## Proof depends on

- [DCJ-indel upper bound for singular genomes](dcj-indel-upper-bound-for-singular-genomes.md)

## Expansion

Neutral or counter-optimal DCJs on one component never lower the combined cost $\Delta d = \|\rho\| + \Delta\lambda$, so the bound is tight when every component is a cycle.

## Sources

- L. Bohnenkämper, M. D. V. Braga, D. Doerr, J. Stoye, "Computing the rearrangement distance of natural genomes", Journal of Computational Biology 28 (2021), Section 3.3, <https://doi.org/10.1089/cmb.2020.0434>, PMCID PMC8082732.
