# Summing tile coordinates gives a wavefront schedule

Take the scattering supernodes $Q_S^1,\ldots,Q_S^k$ of a band of $k\ge 2$ rows meeting the tiling condition. Number the rows within the band and choose an integer $1\le m<k$. Replace the first tile coordinate of each statement $S$ by the wavefront time

$$
W_S(z)=\sum_{j=1}^{m+1}Q_S^j(z),
$$

leaving the other coordinates unchanged. Here $z$ denotes the tile iterators of $S$.

For each dependence edge $e:S\to T$ subject to the band's tiling condition, satisfaction at one of the first $m+1$ tile levels implies satisfaction by the new first coordinate. Explicitly, suppose some $1\le j\le m+1$ has a distance of at least one throughout the edge in tile row $j$, with nonnegative distances in all earlier tile rows. Then

$$
W_T(z')-W_S(z)\ge 1
$$

for every valid parameter vector $p$, every $(x,y)\in P_e(p)$ and all $(x,z)$ and $(y,z')$ in the enlarged domains at $p$. The premise concerns the tile rows, not just the original rows before tiling.

## Depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)
- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Dependence distances in a statement-wise affine transformation](affine-scattering-distances.md)
- [Scattering supernodes for a band of affine rows](scattering-supernodes.md)

## Proof depends on

- [Scattering supernodes preserve the tiling condition](supernodes-preserve-tiling-condition.md)

## Sources

- U. Bondhugula, A. Hartono, J. Ramanujam and P. Sadayappan, [*A Practical Automatic Polyhedral Parallelizer and Locality Optimizer*](https://www.ece.lsu.edu/jxr/Publications-pdf/pldi08.pdf), PLDI 2008, author copy, §2.1, Definition 3 (PDF p. 3) for satisfaction; §5.3, Algorithm 2, line 4 and the wavefront argument beside it (PDF p. 6) for the sum.
