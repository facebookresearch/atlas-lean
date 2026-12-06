# Loop tiling legality for fully permutable loop bands

A contiguous band of $k$ normalized loops inside a perfectly nested affine loop nest can be legally blocked into rectangular tiles of arbitrary positive tile sizes if the band is fully permutable, meaning every dependence carried inside the band has nonnegative components across all $k$ dimensions.

Consider a perfectly nested $d$-deep [affine loop nest](affine-loop-nests-and-iteration-domains.md) with normalized nonnegative iteration domain $\mathcal{D} \subset \mathbb{N}^d$ (so every loop index satisfies $i_r \ge 0$) and [loop-carried dependence distance vectors](array-data-dependence-and-distance-vectors.md) $\mathcal{V} \subset \mathbb{Z}^d$, and fix a contiguous band of loops $B = \{\ell, \ell + 1, \dots, \ell + k - 1\}$ ($1 \le \ell$, $\ell + k - 1 \le d$).

**Fully permutable band.** The band $B$ is *fully permutable* if every permutation of the $k$ loops in $B$ is a legal [unimodular transformation](unimodular-loop-transformations-and-legality.md). Equivalently, for every dependence vector $\vec{d} \in \mathcal{V}$ whose prefix before the band vanishes ($d_1 = \dots = d_{\ell - 1} = 0$), every component in the band is nonnegative:

$$
d_m \ge 0 \qquad \text{for all } m \in \{\ell, \dots, \ell + k - 1\}.
$$

**Rectangular loop tiling.** Given positive integer tile sizes $s_\ell, \dots, s_{\ell + k - 1} \ge 1$, *rectangular tiling* splits each band index $i_m \ge 0$ into a tile index $t_m = \lfloor i_m / s_m \rfloor$ and an intra-tile offset $r_m = i_m \bmod s_m$, ordering executions lexicographically by the tiled index tuple

$$
(i_1, \dots, i_{\ell-1},\; t_\ell, \dots, t_{\ell+k-1},\; r_\ell, \dots, r_{\ell+k-1},\; i_{\ell+k}, \dots, i_d).
$$

**Tiling legality (Wolf–Lam, Section 3.1).** On a normalized nonnegative iteration domain $\mathcal{D} \subset \mathbb{N}^d$ (or for arbitrary tile-origin shifts on $\mathbb{Z}^d$), a contiguous band $B$ of $k$ loops that is fully permutable admits legal rectangular tiling for every choice of positive tile sizes $(s_\ell, \dots, s_{\ell + k - 1}) \in \mathbb{Z}_{\ge 1}^k$; that is, the tiling is legal whenever $B$ is fully permutable ($d_m \ge 0$ for all $m \in B$ whenever $d_1 = \dots = d_{\ell-1} = 0$).

## Proof sketch

- **Sufficiency.** Suppose $B$ is fully permutable and $(\vec{i}, \vec{j})$ is a dependent pair with $\vec{d} = \vec{j} - \vec{i} \in \mathcal{V}$. If $d_r > 0$ for some outer index $r < \ell$, the outer prefix already orders $\vec{i}$ before $\vec{j}$. Otherwise $d_1 = \dots = d_{\ell-1} = 0$ and $d_m \ge 0$ for all $m \in B$, so $i_m \le j_m$ implies $\lfloor i_m / s_m \rfloor \le \lfloor j_m / s_m \rfloor$ for every $m \in B$. Either some tile index strictly increases ($t_m(\vec{i}) < t_m(\vec{j})$, placing the tile of $\vec{i}$ lexicographically before the tile of $\vec{j}$), or all tile indices agree, in which case the intra-tile coordinates preserve $\vec{i} \prec_{\mathrm{lex}} \vec{j}$.

## Expansion

The converse also holds, though no source checked here states it, so it is not part of the statement: if the tiling is legal for every choice of positive tile sizes, the band is fully permutable. Suppose some dependence $(\vec{i}, \vec{j})$ has $d_1 = \dots = d_{\ell-1} = 0$ and $d_m < 0$ for some $m \in B$ (so $i_m > j_m \ge 0$). Because $\mathcal{D} \subset \mathbb{N}^d$, choosing tile sizes $s_q > \max(i_q, j_q)$ for *every* preceding band index $q \in \{\ell, \dots, m - 1\}$ forces $t_q(\vec{i}) = t_q(\vec{j}) = 0$ (since $0 \le i_q, j_q < s_q$) for all $q < m$, while choosing $s_m = 1$ gives $t_m(\vec{i}) = i_m > j_m = t_m(\vec{j})$. Thus $\vec{j}$'s tile executes strictly before $\vec{i}$'s tile, violating the dependence. (For unnormalized domains with negative indices, the same construction applies after shifting the tile origin below $\min(i_q, j_q)$.)

## Depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Unimodular loop transformations and legality criterion](unimodular-loop-transformations-and-legality.md)

## Proof depends on

- [Unimodular loop transformations and legality criterion](unimodular-loop-transformations-and-legality.md)

## Sources

- F. Irigoin and R. Triolet, "Supernode Partitioning", *Proceedings of the 15th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '88)*, 1988, pp. 319–329, [doi:10.1145/73560.73588](https://doi.org/10.1145/73560.73588), Section 2.3.
- M. E. Wolf and M. S. Lam, "A Data Locality Optimizing Algorithm", *Proceedings of ACM SIGPLAN PLDI '91*, 1991, pp. 30–44, [doi:10.1145/113445.113449](https://doi.org/10.1145/113445.113449), Section 3.1 (loops that are fully permutable can be tiled).
