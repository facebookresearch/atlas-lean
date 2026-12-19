# Braga-Stoye solution space of sorting by DCJ

The optimal double-cut-and-join scenarios between two genomes can be counted exactly: components of the adjacency graph are sorted independently, interleaved freely, and a cycle needing d operations admits (d+1)^(d−1) optimal sortings.

Let $A,B$ be genomes on the same genes whose adjacency graph consists of cycles only (as for circular genomes), with components $C_1,\dots,C_m$, where sorting $C_i$ optimally requires $d_i$ double-cut-and-join operations, so that the DCJ distance is $d=d_1+\cdots+d_m$.

**Theorem (Braga–Stoye, 2010).** Under the hypotheses above, the number of optimal DCJ sorting scenarios from $A$ to $B$ is

$$
\#\mathrm{Opt}(A,B)=\frac{d!}{d_1!\cdots d_m!}\ \prod_{i=1}^{m}(d_i+1)^{\,d_i-1}.
$$

Paths of the adjacency graph, which arise for linear chromosomes, contribute analogous explicit factors; the paper also describes the space of optimal scenarios up to commutation of independent operations.

## Depends on

- [The DCJ distance formula](../../../bioinformatics/genome-rearrangements/double-cut-and-join-distance/dcj-distance.md)

## Proof depends on

- [The DCJ distance formula](../../../bioinformatics/genome-rearrangements/double-cut-and-join-distance/dcj-distance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Adjacency graph and optimal DCJ operations per component.
2. Counting optimal sortings of a single cycle/path via Cayley-type formulas.
3. Combining components by multinomials and commutation classes.

## Sources

- [M. D. V. Braga and J. Stoye, *The Solution Space of Sorting by DCJ*, Journal of Computational Biology (2010)](https://doi.org/10.1089/cmb.2010.0109)
