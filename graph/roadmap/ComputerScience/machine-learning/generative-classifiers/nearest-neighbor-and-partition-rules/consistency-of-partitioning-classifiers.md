# Consistency of partitioning (histogram) classification rules

A majority vote over the cells of a partition that does not depend on the data is consistent whenever the cell of $X$ shrinks and contains more and more data points.

Let $(X,Y)$ be a random pair with values in $\mathbb R^d\times\{0,1\}$ and any distribution, and let $(X_1,Y_1),(X_2,Y_2),\dots$ be independent copies of $(X,Y)$, independent of $(X,Y)$. For each $n$ let $\mathcal P_n=\{A_{n1},A_{n2},\dots\}$ be a fixed partition of $\mathbb R^d$ into countably many Borel cells. Let $A_n(x)$ be the cell containing $x$, let $N_n(x)=\#\{i\le n:X_i\in A_n(x)\}$, and let

$$
g_n(x)=\mathbf 1\Bigl\{\sum_{i\le n:\,X_i\in A_n(x)}Y_i>\sum_{i\le n:\,X_i\in A_n(x)}(1-Y_i)\Bigr\},
$$

so the label is $0$ on ties and in empty cells. Let $L(g_n)=\mathbb P(g_n(X)\ne Y\mid X_1,Y_1,\dots,X_n,Y_n)$, and let $L^*$ be the Bayes risk, the smallest value of $\mathbb P(g(X)\ne Y)$ over all measurable $g\colon\mathbb R^d\to\{0,1\}$.

1. If $\operatorname{diam}(A_n(X))\to0$ and $N_n(X)\to\infty$ in probability, then $\mathbb E\,L(g_n)\to L^*$.
2. Let $\mathcal P_n$ consist of the cubes $\prod_{j=1}^d[k_jh_n,(k_j+1)h_n)$, $k\in\mathbb Z^d$, with $h_n\to0$ and $nh_n^d\to\infty$. Then both conditions of the first item hold for every distribution of $(X,Y)$, and moreover $L(g_n)\to L^*$ almost surely. So this cubic histogram rule is universally and strongly universally consistent.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Binary Bayes Classifier](../../pac-learning/1-nearest-neighbor-rule/binary-bayes-classifier.md)

## Proof depends on

- [Regression error bounds for plug-in classification](../bayes-decision-and-discriminant-analysis/plug-in-regression-error-bounds.md)
- [Binary excess risk as weighted disagreement](../bayes-decision-and-discriminant-analysis/binary-excess-risk-identity.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Cauchy–Schwarz for finite sums](../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md)
- [McDiarmid's inequality, upper tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

First check the numbers of the cited theorems in the printed edition, and add the number of the theorem in Section 6.4. A good expansion gives a page to the approximation of $\eta$ by its averages over the cells, one to the number of data points in the cell of $X$ for cubes, and one to the concentration of the $L^1$ error for the strong consistency.

## Sources

- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), <https://doi.org/10.1007/978-1-4612-0711-5>: Section 6.3, Theorem 6.1, for item 1; Section 6.4, the theorem on the cubic histogram rule, for the conditions and the consistency in item 2; Section 9.2, Theorem 9.4 with the remark after its proof, for the almost sure convergence in item 2 (not read; unverified).
- The proof given with this page is derived here.
