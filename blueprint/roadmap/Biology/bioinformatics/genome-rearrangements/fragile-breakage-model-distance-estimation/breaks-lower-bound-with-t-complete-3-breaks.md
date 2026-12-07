# Breaks lower bound with t complete 3-breaks

This page asks how many individual breaks a series of 3-breaks must make when it transforms one genome into another with a given number t of complete 3-breaks. This bounds breakpoint reuse as a function of how many transpositions and three-way fissions the history uses.

**Setting.** A circular genome $P$ on $n = |P|$ synteny blocks is represented by its *black* edges (adjacencies between block extremities). Comparing $P$ with $Q$ on the same blocks gives the *breakpoint graph* $G(P,Q)$. Its edges are the black adjacencies of $P$ and the gray adjacencies of $Q$, and it decomposes into alternating black-gray cycles. A *$k$-break* cuts $k$ adjacencies of a genome and rejoins the $2k$ freed extremities in a new way. A 2-break models reversals, translocations, fusions and fissions, while a 3-break also models transpositions. A $k$-break is *complete* if it actually breaks $k$ adjacencies (a 3-break that breaks only two is a 2-break). The number of *breaks* a series makes is the total number of adjacencies its operations actually break.

The $k$-break distance $d_k(P,Q)$ is the minimum number of $k$-breaks transforming $P$ into $Q$. $c(P,Q)$ is the number of black-gray cycles and $c_{odd}(P,Q)$ the number with an odd number of black edges. So $d_2(P,Q)$, the minimum number of 2-breaks transforming $P$ into $Q$, equals $|P| - c(P,Q)$. Also $d_3(P,Q)$, the minimum number of 3-breaks transforming $P$ into $Q$, equals $\bigl(|P| - c_{odd}(P,Q)\bigr)/2$.

**Theorem.** Let a series of 3-breaks with $t$ complete 3-breaks transform $P$ into $Q$. Then such a series makes at least $d_2(P,Q) + \max\{d_2(P,Q) - t, d_3(P,Q)\}$ breaks, and at least $2 d_2(P,Q) - t$ breaks when $t \le d_2(P,Q) - d_3(P,Q)$.

## Depends on

- [2-break distance between circular genomes](2-break-distance-between-circular-genomes.md)
- [3-break distance between circular genomes](3-break-distance-between-circular-genomes.md)

## Proof depends on

- [Lower bound on breaks made by a k-break series](lower-bound-on-breaks-made-by-k-break-series.md)
- [Number of 3-breaks given t complete 3-breaks](number-of-3-breaks-given-t-complete-3-breaks.md)

## Sources

- M. A. Alekseyev, P. A. Pevzner, "Are there rearrangement hotspots in the human genome?", PLoS Computational Biology (2007), Corollary 7. <https://doi.org/10.1371/journal.pcbi.0030209> (PMC2065889).
