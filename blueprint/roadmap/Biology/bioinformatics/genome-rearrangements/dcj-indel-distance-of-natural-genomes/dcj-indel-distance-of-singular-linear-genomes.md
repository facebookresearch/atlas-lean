# DCJ-indel distance of singular linear genomes

This page gives the exact number of double-cut-and-join operations and indels needed to transform one singular linear genome into another. On linear genomes some DCJs act on two paths of the relational diagram at once, and these DCJs can lower the cost below that of sorting each component separately.

**Setting.** A genome is a set of linear or circular chromosomes over oriented markers. For genomes $A, B$ let $\mathcal{G}$ be the set of common markers (markers occurring in both genomes) and $\mathcal{U}$ the exclusive markers (markers occurring in only one); the genomes are *singular* if every common marker occurs once in each. The DCJ-indel distance $d_{\mathrm{DCJ}}^{\mathrm{id}}(A,B)$ is the minimum number of double-cut-and-join operations and indels (insertion or deletion of a contiguous block of exclusive markers) transforming $A$ into $B$.

**Relational diagram.** $R(A,B)$ has a vertex for each extremity of each marker occurrence, adjacency edges for adjacencies of $A$ and of $B$, extremity edges joining the same extremity of a common marker in $A$ and $B$, and an indel edge joining the two extremities of each maximal block of exclusive markers. Its components are cycles and paths ($AA$-, $BB$- or $AB$-paths, by the genomes of their endpoints). A *run* of a component $C$ is a maximal subpath whose first and last edges are indel edges and whose indel edges all belong to the same genome; let $\Lambda(C)$ be the number of runs. The *indel-potential* is

$$\lambda(C) = \begin{cases} 0, & \Lambda(C) = 0,\\ \big\lceil (\Lambda(C)+1)/2 \big\rceil, & \Lambda(C) \ge 1.\end{cases}$$

**Recombinations.** A DCJ $\rho$ has DCJ-cost $\|\rho\| = 0$ (optimal) if it increases the number of $AB$-cycles by one or the number of $AB$-paths by two, $\|\rho\| = 1$ (neutral) if it changes neither number, and $\|\rho\| = 2$ (counter-optimal) if it decreases the number of $AB$-cycles by one or the number of $AB$-paths by two. Its indel-cost is $\Delta\lambda = \lambda_1 - \lambda_0$, where $\lambda_0$ and $\lambda_1$ are the sums of the indel-potentials of the components of the diagram before and after $\rho$. Its DCJ-indel cost is $\Delta d = \|\rho\| + \Delta\lambda$. A *recombination* is a DCJ whose two cuts lie on two distinct components, its sources, and the components it produces are its resultants. A recombination whose sources are both paths and whose $\Delta d$ is negative is *deducting*. Deducting recombinations are *chained* when resultants of some are sources of others. The groups of chained deducting recombinations whose sources are original paths of $R(A,B)$ are classified, by the parity of the number of runs of their paths and the genome of the first run, into six families. $P, Q, T, S, M, N$ denote the numbers of deductions in the corresponding chained recombination groups, obtained by greedily maximizing the families in the order $P, Q, T, S, M, N$.

**Theorem.** Let $A, B$ be singular linear genomes, let $c$ be the number of $AB$-cycles (cycles with at least two extremity edges; circular singletons, cycles made only of indel and adjacency edges of one genome, are not counted) and $i$ the number of $AB$-paths of $R(A,B)$, and let the sum run over all components $C$ of $R(A,B)$. Then $d_{\mathrm{DCJ}}^{\mathrm{id}}(A,B) = |\mathcal{G}| - c - \frac{i}{2} + \sum_C\lambda(C) - \delta$, where $\delta = 2P + 3Q + 2T + S + 2M + N$ counts the deductions achieved by greedily maximizing six families $P, Q, T, S, M, N$ of chained *deducting recombinations* (DCJs acting on two paths whose DCJ-indel cost $\Delta d$ is negative).

## Depends on

None.

## Proof depends on

- [DCJ-indel upper bound for singular genomes](dcj-indel-upper-bound-for-singular-genomes.md)

## Expansion

On linear genomes a recombination cuts two different paths; only path types matter through the parity of their number of runs and the genome of the first run, and an exhaustive table of such types yields the chained groups whose sources are original paths, so the greedy count $\delta$ is optimal.

## Sources

- L. Bohnenkämper, M. D. V. Braga, D. Doerr, J. Stoye, "Computing the rearrangement distance of natural genomes", Journal of Computational Biology 28 (2021), Section 3.4 (Theorem 1), <https://doi.org/10.1089/cmb.2020.0434>, PMCID PMC8082732.
