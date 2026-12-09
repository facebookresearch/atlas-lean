# 2-break distance between circular genomes

This page asks for the least number of 2-breaks (reversals, translocations, fusions and fissions) that transform one circular genome into another on the same synteny blocks. It gives the answer in terms of the cycles of their breakpoint graph.

**Setting.** A circular genome $P$ on $n = |P|$ synteny blocks is represented by its *black* edges (adjacencies between block extremities). Comparing $P$ with $Q$ on the same blocks gives the *breakpoint graph* $G(P,Q)$. Its edges are the black adjacencies of $P$ and the gray adjacencies of $Q$, and it decomposes into alternating black-gray cycles. A *2-break* cuts 2 adjacencies of a genome and rejoins the 4 freed extremities in a new way. It models reversals, translocations, fusions and fissions. The 2-break distance $d_2(P,Q)$ is the minimum number of 2-breaks transforming $P$ into $Q$. $c(P,Q)$ is the number of black-gray cycles.

**Theorem.** For circular genomes $P$ and $Q$ on the same synteny blocks, $d_2(P,Q) = |P| - c(P,Q)$.

## Depends on

- [Double-cut-and-join distance formula](../double-cut-and-join-distance/dcj-distance.md)

## Proof depends on

None.

## Expansion

A 2-break removes two black edges and adds two, so it changes the number of black-gray cycles by at most one. Every nontrivial cycle can be split by some 2-break. The identity graph has $|P|$ trivial cycles, and this gives the formula (the circular-genome case of the double-cut-and-join distance).

## Sources

- M. A. Alekseyev, P. A. Pevzner, "Are there rearrangement hotspots in the human genome?", PLoS Computational Biology (2007), Theorem 1. <https://doi.org/10.1371/journal.pcbi.0030209> (PMC2065889).
