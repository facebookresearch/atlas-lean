# Gaussian lower bound for sparse and full linear aggregation

Let $n\ge 2$ and $M\ge 10$ be integers and let $1\le k\le M$ be an integer. Observe $n$ independent copies of $(X,Y)$ with $X$ a random vector of law $P_X$ and $Y=f(X)+\xi$, where $\xi$ is independent of $X$ with law $\mathcal N(0,\sigma^2)$, $\sigma^2>0$. Write $\|h\|_2^2=\int h^2\,dP_X$.

Fix a dictionary $f_1,\ldots,f_M$ orthonormal in $L^2(P_X)$, so $\int f_i f_j\,dP_X$ equals one for $i=j$ and zero otherwise. Let $F_k$ consist of all real linear combinations of these functions with at most $k$ nonzero coefficients.

There is an absolute constant $c>0$ such that for every estimator $\widehat f$ constructed measurably from the sample and the dictionary, some regression function $f\in F_k$ satisfies

$$
\mathbb E_f\|\widehat f-f\|_2^2-\inf_{h\in F_k}\|h-f\|_2^2
\ge c\,\frac{\sigma^2 k}{n}\left(1+\log\frac{M}{k}\right).
$$

The expectation is under $f$ and the logarithm is natural. There is no prescribed norm bound on $f$. For $k=M\le n$ the comparator is the full span and the lower bound is $c\sigma^2 M/n$.

## Depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian (normal) distribution on the real line](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Local packing lower bound for Gaussian regression](local-packing-gaussian-regression-lower-bound.md)
- The Hamming packing of sparse ternary vectors and the reduction to sparsity at most half the dictionary size in Appendix C.4, case 2.

## Sources

- Z. Wang, S. Paterlini, F. Gao and Y. Yang, [*Adaptive Minimax Regression Estimation over Sparse $\ell_q$-Hulls*](https://jmlr.org/papers/volume15/wang14b/wang14b.pdf), Journal of Machine Learning Research 15 (2014), §2.1, pp. 1679–1680 (sample, dictionary and sparse class), §3.2, pp. 1684 and 1686–1687 (case 2, Theorem 8(i) and the linear case), Appendix C.4, pp. 1702 and 1704 (choice of witness and packing).
