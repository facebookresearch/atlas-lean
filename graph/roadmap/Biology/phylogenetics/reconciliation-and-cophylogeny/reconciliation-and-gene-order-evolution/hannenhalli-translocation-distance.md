# Hannenhalli's polynomial-time translocation distance

For multichromosomal genomes with the same genes, transformed only by reciprocal translocations, the translocation distance obeys a duality formula in terms of the breakpoint graph and is computable in polynomial time.

Let $A$ and $B$ be genomes on the same $n$ signed genes, each consisting of $N$ linear chromosomes with matching telomere structure, and let a reciprocal translocation exchange the tails of two chromosomes. Let $c(A,B)$ be the number of cycles of the breakpoint graph of $A$ and $B$, $s(A,B)$ the number of minimal subpermutations, and $o(A,B)\in\{0,1\}$ a parity correction, all computable from the breakpoint graph.

**Theorem (Hannenhalli, 1996).** Under the hypotheses above, the minimum number of reciprocal translocations transforming $A$ into $B$ is

$$
d_{\mathrm{tr}}(A,B)=n-N-c(A,B)+s(A,B)+o(A,B),
$$

and it is computable in polynomial time. The algorithmic part of the original argument was later completed by Bergeron, Mixtacki and Stoye, who confirmed the distance formula.

## Depends on

None.

## Proof depends on

- [Hannenhalli–Pevzner duality](../../../bioinformatics/genome-rearrangements/signed-reversal-distance/sdist-eq.md)
- [The DCJ distance formula](../../../bioinformatics/genome-rearrangements/double-cut-and-join-distance/dcj-distance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Signed multichromosomal genomes and reciprocal translocations.
2. Breakpoint graph and the translocation distance formula with obstacles.
3. Polynomial-time sorting algorithm.

## Sources

- [S. Hannenhalli, *Polynomial-time algorithm for computing translocation distance between genomes*, Discrete Applied Mathematics (1996)](https://doi.org/10.1016/s0166-218x(96)00061-3)
