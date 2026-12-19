# Scattering supernodes preserve the tiling condition

Let a band of $k\ge 1$ consecutive scattering rows meet the tiling condition. Thus on each legality edge $e:S\to T$ not satisfied at a level before the band, for every valid parameter vector $p$ and pair $(x,y)\in P_e(p)$,

$$
\phi_S^j(x)\le \phi_T^j(y)\qquad (1\le j\le k),
$$

where the rows are numbered within the band. Form the scattering supernodes with any positive integer tile sizes $\tau_1,\ldots,\tau_k$, using the same sizes for all statements.

Then the inserted rows also meet the tiling condition. For every such edge and pair, and all tile iterators $z,z'$ with $(x,z)$ and $(y,z')$ in the respective enlarged domains at $p$,

$$
Q_S^j(z)\le Q_T^j(z')\qquad (1\le j\le k).
$$

This includes $S=T$. Equality is allowed even when the original row increases strictly.

## Depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)
- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Dependence distances in a statement-wise affine transformation](affine-scattering-distances.md)
- [Scattering supernodes for a band of affine rows](scattering-supernodes.md)

## Proof depends on

None.

## Sources

- U. Bondhugula, A. Hartono, J. Ramanujam and P. Sadayappan, [*A Practical Automatic Polyhedral Parallelizer and Locality Optimizer*](https://www.ece.lsu.edu/jxr/Publications-pdf/pldi08.pdf), PLDI 2008, author copy, §3.1, (2) and partial tiling (PDF p. 3); §5.2, Algorithm 1 and Theorem 1 with its proof (PDF p. 5).
