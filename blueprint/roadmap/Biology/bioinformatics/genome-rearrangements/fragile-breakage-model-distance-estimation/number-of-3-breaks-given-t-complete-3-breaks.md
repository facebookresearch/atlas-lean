# Number of 3-breaks given t complete 3-breaks

This page asks how long a series of 3-breaks that transforms one circular genome into another must be when it may use only a given number t of complete 3-breaks. Complete 3-breaks are those that really break three adjacencies, such as transpositions.

**Setting.** A circular genome $P$ on $n = |P|$ synteny blocks is represented by its *black* edges (adjacencies between block extremities). Comparing $P$ with $Q$ on the same blocks gives the *breakpoint graph* $G(P,Q)$. Its edges are the black adjacencies of $P$ and the gray adjacencies of $Q$, and it decomposes into alternating black-gray cycles. A *$k$-break* cuts $k$ adjacencies of a genome and rejoins the $2k$ freed extremities in a new way. A 2-break models reversals, translocations, fusions and fissions, while a 3-break also models transpositions. A $k$-break is *complete* if it actually breaks $k$ adjacencies (a 3-break that breaks only two is a 2-break).

The $k$-break distance $d_k(P,Q)$ is the minimum number of $k$-breaks transforming $P$ into $Q$. $c(P,Q)$ is the number of black-gray cycles and $c_{odd}(P,Q)$ the number with an odd number of black edges. So $d_2(P,Q)$, the minimum number of 2-breaks transforming $P$ into $Q$, equals $|P| - c(P,Q)$. Also $d_3(P,Q)$, the minimum number of 3-breaks transforming $P$ into $Q$, equals $\bigl(|P| - c_{odd}(P,Q)\bigr)/2$.

**Theorem.** For genomes $P$ and $Q$, a series of $m$ 3-breaks with $t$ complete 3-breaks transforming $P$ into $Q$ has $m \ge \max\{d_2(P,Q) - t,\ d_3(P,Q)\}$, and this is attained with at most $t$ complete 3-breaks.

## Depends on

- [2-break distance between circular genomes](2-break-distance-between-circular-genomes.md)
- [3-break distance between circular genomes](3-break-distance-between-circular-genomes.md)

## Proof depends on

- [2-break distance between circular genomes](2-break-distance-between-circular-genomes.md)
- [3-break distance between circular genomes](3-break-distance-between-circular-genomes.md)

## Expansion

The counting trades complete 3-breaks against 2-breaks. Each complete 3-break can do the work of at most two 2-breaks in cycle count.

## Sources

- M. A. Alekseyev, P. A. Pevzner, "Are there rearrangement hotspots in the human genome?", PLoS Computational Biology (2007), Theorem 6. <https://doi.org/10.1371/journal.pcbi.0030209> (PMC2065889).
