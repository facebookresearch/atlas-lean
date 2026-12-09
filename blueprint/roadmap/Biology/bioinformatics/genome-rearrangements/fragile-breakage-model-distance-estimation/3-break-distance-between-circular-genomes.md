# 3-break distance between circular genomes

This page asks for the least number of 3-breaks, which also model transpositions, that transform one circular genome into another on the same synteny blocks. It gives the answer in terms of the odd cycles of their breakpoint graph.

**Setting.** A circular genome $P$ on $n = |P|$ synteny blocks is represented by its *black* edges (adjacencies between block extremities). Comparing $P$ with $Q$ on the same blocks gives the *breakpoint graph* $G(P,Q)$. Its edges are the black adjacencies of $P$ and the gray adjacencies of $Q$, and it decomposes into alternating black-gray cycles. A *$k$-break* cuts $k$ adjacencies of a genome and rejoins the $2k$ freed extremities in a new way. A 2-break models reversals, translocations, fusions and fissions, while a 3-break also models transpositions. The 3-break distance $d_3(P,Q)$ is the minimum number of 3-breaks transforming $P$ into $Q$. $c_{odd}(P,Q)$ is the number of black-gray cycles with an odd number of black edges.

**Theorem.** For circular genomes $P$ and $Q$ on the same synteny blocks, $d_3(P,Q) = \bigl(|P| - c_{odd}(P,Q)\bigr)/2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A 3-break can raise the number of odd cycles by at most two. It does so by splitting an odd cycle into three odd ones, or an even cycle into two odd ones. The target has $|P|$ odd cycles, and this gives the formula.

## Sources

- M. A. Alekseyev, P. A. Pevzner, "Are there rearrangement hotspots in the human genome?", PLoS Computational Biology (2007), Theorem 2. <https://doi.org/10.1371/journal.pcbi.0030209> (PMC2065889).
