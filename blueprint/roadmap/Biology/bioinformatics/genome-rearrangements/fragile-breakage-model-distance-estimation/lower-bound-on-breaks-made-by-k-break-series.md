# Lower bound on breaks made by a k-break series

This page asks how many individual breaks a series of k-breaks must make when it transforms one circular genome into another. It also asks whether a series of 3-breaks can make the fewest possible breaks. This bounds breakpoint reuse in a rearrangement history.

**Setting.** A circular genome $P$ on $n = |P|$ synteny blocks is represented by its *black* edges (adjacencies between block extremities). Comparing $P$ with $Q$ on the same blocks gives the *breakpoint graph* $G(P,Q)$. Its edges are the black adjacencies of $P$ and the gray adjacencies of $Q$, and it decomposes into alternating black-gray cycles. A *$k$-break* cuts $k$ adjacencies of a genome and rejoins the $2k$ freed extremities in a new way. A 2-break models reversals, translocations, fusions and fissions, while a 3-break also models transpositions. The number of *breaks* a series makes is the total number of adjacencies its operations actually break. A $k$-break is *complete* if it actually breaks $k$ adjacencies (a 3-break that breaks only two is a 2-break).

The $k$-break distance $d_k(P,Q)$ is the minimum number of $k$-breaks transforming $P$ into $Q$. $c(P,Q)$ is the number of black-gray cycles and $c_{odd}(P,Q)$ the number with an odd number of black edges. So $d_2(P,Q)$, the minimum number of 2-breaks transforming $P$ into $Q$, equals $|P| - c(P,Q)$. Also $d_3(P,Q)$, the minimum number of 3-breaks transforming $P$ into $Q$, equals $\bigl(|P| - c_{odd}(P,Q)\bigr)/2$.

**Theorem.** For circular genomes $P$ and $Q$, any series of $m$ $k$-breaks transforming $P$ into $Q$ makes at least $m + d_2(P,Q)$ breaks; some series of $d_3(P,Q)$ 3-breaks makes exactly $d_3(P,Q) + d_2(P,Q)$ breaks.

## Depends on

- [2-break distance between circular genomes](2-break-distance-between-circular-genomes.md)
- [3-break distance between circular genomes](3-break-distance-between-circular-genomes.md)

## Proof depends on

- [2-break distance between circular genomes](2-break-distance-between-circular-genomes.md)
- [3-break distance between circular genomes](3-break-distance-between-circular-genomes.md)

## Expansion

A single operation that makes $\beta$ breaks raises the cycle count by at most $\beta - 1$. Summing over $m$ operations gives $|P| - c(P,Q) \le (\text{breaks}) - m$. The bound is robust to the "transpositions cause apparent reuse" objection because it holds for every series of 3-breaks.

## Sources

- M. A. Alekseyev, P. A. Pevzner, "Are there rearrangement hotspots in the human genome?", PLoS Computational Biology (2007), Theorem 4. <https://doi.org/10.1371/journal.pcbi.0030209> (PMC2065889).
