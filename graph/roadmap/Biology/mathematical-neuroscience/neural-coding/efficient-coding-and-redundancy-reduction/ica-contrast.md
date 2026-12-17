# Contrast for independent component analysis

Fix an integer $N\ge 2$. Let $\mathcal P_N$ be the set of Lebesgue probability densities, identified when equal almost everywhere, of mean-zero random vectors in $\mathbb R^N$ with finite second moments and invertible covariance. Write $p_U$ for the density class of such a vector $U$. Let $\mathcal P$ be a nonempty subset of $\mathcal P_N$ closed under invertible linear transformations: if $p_U\in\mathcal P$, then $p_{AU}\in\mathcal P$ for every invertible real $N\times N$ matrix $A$. A contrast on $\mathcal P$ is a function $C:\mathcal P\to\mathbb R$ satisfying the following conditions for every random vector $U$ with $p_U\in\mathcal P$:

1. $C(p_{PU})=C(p_U)$ for every $N\times N$ permutation matrix $P$, which acts by reordering the coordinates.
2. $C(p_{DU})=C(p_U)$ for every real $N\times N$ diagonal matrix $D$ with nonzero diagonal entries.
3. If the coordinates of $U$ are mutually independent, meaning that their joint density equals the product of their marginal densities almost everywhere, then $C(p_{AU})\le C(p_U)$ for every invertible real $N\times N$ matrix $A$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Comon, "Independent component analysis, a new concept?", Signal Processing 36(3) (1994), 287–314, doi:10.1016/0165-1684(94)90029-9, §2.4, Definition 5, p. 293.
