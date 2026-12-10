# Weighted AM–GM inequality

For nonnegative reals $z_i$ and nonnegative weights $w_i$ summing to one, the weighted geometric mean $\prod_i z_i^{\,w_i}$ is at most the weighted arithmetic mean $\sum_i w_i z_i$, with equality, when all weights are positive, exactly when the $z_i$ are equal.

## Idea

The inequality is the concavity of the logarithm applied to the points $z_i$ with weights $w_i$, and taking all weights equal gives the classical inequality between the geometric and arithmetic means. The equality case, for positive weights, follows from strict concavity of the logarithm.

## Statements

- [Weighted AM–GM inequality](weighted-am-gm-inequality.md)
- [Equality in the weighted AM–GM inequality](equality-in-the-weighted-am-gm-inequality.md)

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Mathlib/Analysis/MeanInequalities.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/MeanInequalities.lean): `Real.geom_mean_le_arith_mean_weighted` and `Real.geom_mean_eq_arith_mean_weighted_iff_of_pos`.
