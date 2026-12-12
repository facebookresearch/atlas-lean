# Walk-summability implies convergence and exact means for Gaussian belief propagation

In a walk-summable Gaussian graphical model, parallel Gaussian belief propagation from uninformative messages converges, its means are exact, and its variances are sums over backtracking self-return walks.

**Theorem (walk-summability).** Let $x\sim N(J^{-1}h,J^{-1})$ on a finite graph $G$ with information matrix $J$ positive definite and supported on the diagonal and the edges of $G$, normalized so that $J=I-R$ with $R$ having zero diagonal. Call the model walk-summable if the spectral radius of the entrywise absolute value $|R|$ is less than $1$. Then: (1) for walks $w$ in $G$ with weight $\phi(w)$ the product of $R$-entries along $w$, the walk sums $\sum_{w:u\to v}\phi(w)$ converge absolutely and equal $(J^{-1})_{uv}$; (2) Gaussian belief propagation with parallel updates, initialized with uninformative messages (zero information), is well-posed and converges; (3) its means converge to the exact means $(J^{-1}h)_v$; (4) its variances converge to the sums over backtracking self-return walks at each vertex. If moreover $R\ge0$ entrywise (an attractive model), all walk weights are nonnegative and the limiting variances are at most the exact variances. Strictly diagonally dominant ($\sum_{j\ne i}|R_{ij}|<1$ for every $i$), attractive positive definite, and tree-structured positive definite models are walk-summable; weak diagonal dominance is not enough (on a triangle with off-diagonal entries $\tfrac12,\tfrac12,-\tfrac12$ of $R$, $J$ is positive definite and weakly dominant but $\rho(|R|)=1$).

## Expansion

Write $J^{-1}=\sum_{k\ge0}R^k$, which converges absolutely under walk-summability, and interpret entries of $R^k$ as walk sums of length $k$. Gaussian belief propagation on the computation tree computes sums over walks there, which correspond to all walks for the means and to backtracking self-return walks for the variances. Without a sign condition the backtracking sum can exceed the exact variance. A good expansion adds pages for walk sums, the Neumann-series representation, the computation-tree interpretation of Gaussian belief propagation and the walk-summable model classes.

## Depends on

- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)
- [Partial correlation from the precision matrix](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/partial-correlation-eq.md)
- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)

## Proof depends on

- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)
- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)

## Sources

- D. M. Malioutov, J. K. Johnson, A. S. Willsky, *Walk-sums and belief propagation in Gaussian graphical models*, Journal of Machine Learning Research 7:2031-2064, 2006. Section 3 (walk-summability, Propositions 10-11) and Proposition 21. [https://jmlr.org/papers/v7/malioutov06a.html](https://jmlr.org/papers/v7/malioutov06a.html)
