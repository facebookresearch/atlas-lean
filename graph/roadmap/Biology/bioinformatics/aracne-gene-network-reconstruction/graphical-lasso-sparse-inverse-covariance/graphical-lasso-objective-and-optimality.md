# Graphical lasso estimate

Let $I$ be a finite index set with decidable equality, possibly empty, and let
$P$, $S$, and $\Theta$ be real matrices indexed by $I \times I$. For a real
symmetric positive definite matrix $A$, write

$$
F_{P,S}(A) = \log\det A - \operatorname{tr}(SA) - \sum_{i,j\in I} P_{ij}|A_{ij}|.
$$

The matrix $\Theta$ is a **graphical lasso estimate** for $S$ with entrywise
penalties $P$ if and only if $\Theta$ is symmetric positive definite and
$F_{P,S}(A) \le F_{P,S}(\Theta)$ for every symmetric positive definite $A$.
There is no symmetry, sign, or definiteness assumption on $P$ or $S$ in this
definition. The sum is over all ordered pairs, diagonal included. When $I$
is empty, the sum and trace are zero and the determinant is one.

For a constant penalty $P_{ij}=\rho$, the penalty term is
$\rho\sum_{i,j\in I}|A_{ij}|$. An unpenalized diagonal corresponds to
$P_{ii}=0$ for all $i\in I$.

## Related results

- [Gaussian log-likelihood of a precision matrix](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/gauss-log-lik.md)
- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)
- [Existence and uniqueness for a positive constant penalty](../exists-unique-is-graphical-lasso-estimat-2.md)
- [Optimality conditions for a constant penalty](../is-graphical-lasso-estimate-const-iff.md) and [for entrywise penalties](../is-graphical-lasso-estimate-iff.md)
- [Diagonal of the covariance estimate for a constant penalty](../inv-apply-self-const.md) and [for entrywise penalties](../inv-apply-self.md)

## Sources

- J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the graphical lasso", *Biostatistics* 9 (2008), 432–441, <https://doi.org/10.1093/biostatistics/kxm045>. Equation (2.1) and Remarks 2.1 and 2.2.
