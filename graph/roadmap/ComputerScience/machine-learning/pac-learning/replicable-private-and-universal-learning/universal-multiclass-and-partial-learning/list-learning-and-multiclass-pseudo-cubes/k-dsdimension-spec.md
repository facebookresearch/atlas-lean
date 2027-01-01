# The `k`-pseudo-cube and `k`-DS dimension specification

For positive `k`
and a nonempty hypothesis class, the dimension is the largest shattered tuple
length, or infinity when those lengths are unbounded. Empty tuples are shattered,
and singleton classes have dimension zero. In positive dimension the Boolean
1-pseudo-cubes are exactly the full cubes. A nonempty Boolean class 1-DS shatters a
tuple exactly when its entries are pairwise distinct and it VC-shatters their set. The
dimension therefore equals the supremum of
VC-shattered finite-set sizes, including infinity. Its equality with the
natural-number-valued `vcDim` requires `HasFiniteVCDim`.

The pseudo-cube definition is Definition 4 of M. Charikar and C. Pabbaraju,
*A Characterization of List Learnability*, STOC (2023), arXiv:2211.04956.
For `k = 1`, see N. Brukhim, D. Carmon, I. Dinur, S. Moran and A. Yehudayoff,
*A Characterization of Multiclass Learnability*, FOCS (2022), arXiv:2203.01550,
and A. Daniely and S. Shalev-Shwartz, *Optimal Learners for Multiclass Problems*,
COLT (2014), PMLR 35. No finiteness assumption is imposed on labels or hypotheses.

## Background

- [k-pseudo-cubes and the k-DS dimension](k-pseudo-cube.md)
