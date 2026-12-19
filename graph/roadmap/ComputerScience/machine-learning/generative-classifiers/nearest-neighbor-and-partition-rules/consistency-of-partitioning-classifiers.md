# Consistency of partitioning (histogram) classification rules

A majority vote over cells of a data-independent partition is consistent whenever the cell of $X$ shrinks and contains more and more data points.

**Theorem (consistency of partitioning rules).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ have any distribution and let $\mathcal P_n=\{A_{n1},A_{n2},\dots\}$ be a partition of $\mathbb R^d$ into Borel cells chosen independently of the data. Let $A_n(x)$ be the cell containing $x$, $N(x)=\#\{i\le n:X_i\in A_n(x)\}$, and $g_n(x)=\mathbf 1\{\sum_{i:X_i\in A_n(x)}Y_i>\sum_{i:X_i\in A_n(x)}(1-Y_i)\}$ (label $0$ on ties and empty cells). If

1. $\operatorname{diam}(A_n(X))\to0$ in probability, and
2. $N(X)\to\infty$ in probability,

then $\mathbb E\,L(g_n)\to L^*$. In particular the cubic histogram rule with side length $h_n$ is universally consistent when $h_n\to0$ and $nh_n^d\to\infty$, and in that case it is also strongly universally consistent.

## Expansion

Write the partitioning estimate of $\eta$ as a local average with weights $1/N(x)$ on the points of the cell. Bound the variance term by $\mathbb E[1/N(X)\,\mathbf 1\{N(X)>0\}]$ plus $\mathbb P(N(X)=0)$, both vanishing under condition 2, and the bias term by approximating $\eta$ with uniformly continuous functions under condition 1. Apply the plug-in excess-risk bound. For the cubic histogram, verify both conditions; strong consistency follows from a bounded-differences concentration argument.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Regression error bounds for plug-in classification](../bayes-decision-and-discriminant-analysis/plug-in-regression-error-bounds.md)

## Sources

- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 6 (partitioning rules) and Chapter 9 (the regular histogram rule). <https://doi.org/10.1007/978-1-4612-0711-5>
