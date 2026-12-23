# Hazel's selection index

Let $G=(G_1,\ldots,G_n)$ be a vector of breeding values and $X=(X_1,\ldots,X_n)$ a vector of phenotypic measurements, both real random vectors on the same probability space, with $n\ge 1$. For economic weights $a\in\mathbb R^n$ and index weights $b\in\mathbb R^n$, the aggregate breeding value and the selection index are

$$H=\sum_{i=1}^n a_iG_i,\qquad I_b=\sum_{i=1}^n b_iX_i.$$

Assume that $H$ and each $X_i$ have finite, positive variance. Write $\sigma_U$ for the standard deviation of $U$ and $r_{UV}$ for the Pearson correlation of $U$ and $V$. Suppose the correlation matrix $R=(r_{X_iX_j})_{i,j}$ is nonsingular. Put $q=(r_{X_iH})_i$, $P=(\operatorname{Cov}(X_i,X_j))_{i,j}$ and $c=(\operatorname{Cov}(X_i,H))_i$.

The multiple-regression coefficients $w=P^{-1}c$ of $H$ on $X$ are the unique solution of $Pw=c$. Equivalently, their standardized values $\beta_i=w_i\sigma_{X_i}/\sigma_H$ are the unique solution of

$$\sum_{j=1}^n r_{X_iX_j}\beta_j=r_{X_iH},\qquad i=1,\ldots,n.$$

Every $b\ne 0$ gives an index of positive variance.

- If $q\ne 0$, the correlation $r_{I_bH}$ is largest over $b\ne 0$ exactly when $b=t w$ for some $t>0$. Among these maximizers, only $b=w$ solves $Pb=c$.
- If $q=0$, then $w=0$ and $r_{I_bH}=0$ for every $b\ne 0$.

The criterion is correlation, not expected progress from selection. The given $G$ and $X$ need not satisfy the [Smith–Hazel model](smith-hazel/model.md). For that special case, see also the [formula for the aggregate variance](smith-hazel-index/variance-aggregate.md).

## Depends on

- [Measurable space](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Population standard deviation](../../../Probability/causal-inference/standardized-selection/population-sd.md)
- [Pearson correlation](../../../Probability/causal-inference/standardized-selection/pearson-ratio.md)
- [Covariance](../../../Probability/moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)
- [Covariance matrix of a random vector](../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Two-sided invertibility](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Inverse of a square matrix](../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)

## Proof depends on

- [Diagonal matrix](../../../LinearAlgebra/special-matrices/diagonal-matrices/putting-a-family-on-the-diagonal.md)
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Positive semidefiniteness of the covariance matrix](../../../Probability/moments/variances-and-covariances/covariance-matrices/pos-semidef-covariance-matrix.md)
- [Positive definiteness and positive variance of nonzero linear combinations](../../../Probability/moments/variances-and-covariances/covariance-matrices/pos-def-covariance-matrix-iff.md)
- [The Smith–Hazel model](smith-hazel/model.md)
- [Smith–Hazel phenotype](smith-hazel/phenotype.md)
- [Smith–Hazel aggregate breeding value](smith-hazel/aggregate.md)
- [Smith–Hazel index](smith-hazel/index-2.md)
- [Smith–Hazel regression weights](smith-hazel/regression-weights.md)
- [Hazel's normal equations](smith-hazel-index/normal-equations-iff.md)
- [Hazel's normal equations in correlation form](smith-hazel-index/standardized-normal-equations.md)
- [Smith–Hazel correlation bound](smith-hazel-index/pearson-ratio-le.md)
- [Equality in the Smith–Hazel correlation bound](smith-hazel-index/pearson-ratio-eq-upper-iff.md)
- [Zero correlation of every linear score for zero cross-covariance](../../../Probability/causal-inference/standardized-selection/pearson-ratio-linear-eq-zero-of-cross-co.md)

## Sources

- L. N. Hazel, The genetic basis for constructing selection indexes, Genetics 28 (1943), 476–490. <https://doi.org/10.1093/genetics/28.6.476>
