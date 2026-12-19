# Rank bound for between-class scatter

Let $K\ge 2$ and $p\ge 1$ be integers. For $1\le k\le K$ let $\mu_k\in\mathbb R^p$ be a class mean and $\pi_k>0$ its class probability, with $\sum_{k=1}^K\pi_k=1$. Write $\bar\mu=\sum_{k=1}^K\pi_k\mu_k$ for the weighted mean. The between-class scatter matrix

$$
S_B=\sum_{k=1}^K\pi_k(\mu_k-\bar\mu)(\mu_k-\bar\mu)^\top
$$

has $\operatorname{rank}(S_B)\le K-1$. The class means need not be distinct.

## Depends on

- [Weighted mean](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)
- [Weighted scatter matrix](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-scatter.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Weighted residuals sum to zero](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/sum-smul-sub-weighted-mean.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Rank of a product of matrices](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-matrix-product/rank-of-a-product.md)

## Sources

- T. Wang, E. Dobriban, M. Gataric and R. J. Samworth, [*Sharp-SSL: Selective High-Dimensional Axis-Aligned Random Projections for Semi-Supervised Learning*](https://researchonline.lse.ac.uk/id/eprint/122552/3/Sharp-SSL_Selective_High-Dimensional_Axis-Aligned_Random_Projections_for_Semi-Supervised_Learning.pdf), Journal of the American Statistical Association, online edition (2024), notation on p. 2 and §2, (1), p. 3: the probability-weighted matrix and its rank bound.
- P. Howland, M. Jeon and H. Park, [*Structure Preserving Dimension Reduction for Clustered Text Data Based on the Generalized Singular Value Decomposition*](https://faculty.cc.gatech.edu/~hpark/papers/39366.pdf), SIAM Journal on Matrix Analysis and Applications 25(1) (2003), §2, (9), (11) and the paragraph after (17), pp. 167–169: the centered-column factorization and rank argument with class counts as weights.
