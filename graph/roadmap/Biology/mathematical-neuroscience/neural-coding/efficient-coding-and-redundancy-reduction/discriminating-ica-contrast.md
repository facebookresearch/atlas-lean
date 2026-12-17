# Discriminating contrast for independent component analysis

Fix an integer $N\ge 2$. Let $\mathcal P_N$ be the set of Lebesgue probability densities, identified when equal almost everywhere, of mean-zero random vectors in $\mathbb R^N$ with finite second moments and invertible covariance. Write $p_U$ for the density class of such a vector $U$ and $p_{AU}$ for the density class of its image under an invertible real $N\times N$ matrix $A$. Let $C$ be a contrast on a nonempty subset $\mathcal P\subseteq\mathcal P_N$ closed under invertible real linear transformations, and let $E$ be a set of such random vectors $U$ with $p_U\in\mathcal P$. The contrast is discriminating on $E$ if, for every $U\in E$ with mutually independent coordinates and every invertible real $N\times N$ matrix $A$, the equality $C(p_{AU})=C(p_U)$ implies $A=DP$ for some invertible real $N\times N$ diagonal matrix $D$ and $N\times N$ permutation matrix $P$.

## Depends on

- [Contrast for independent component analysis](ica-contrast.md)

## Proof depends on

None.

## Sources

- P. Comon, "Independent component analysis, a new concept?", Signal Processing 36(3) (1994), 287–314, doi:10.1016/0165-1684(94)90029-9, §2.4, Definition 6, p. 294.
