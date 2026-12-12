# Existence thresholds for the Gaussian graphical model MLE on chordal graphs and cycles

On chordal graphs the Gaussian graphical model MLE exists almost surely exactly when the sample size reaches the largest clique size; on a cycle of length at least four it exists almost surely from three samples on, and with probability strictly between zero and one with two.

**Theorem (existence thresholds).** Let $G$ be a graph on $V=\{1,\dots,p\}$ and $X^{(1)},\dots,X^{(n)}$ i.i.d. $N_p(0,\Sigma)$ with $\Sigma$ positive definite. Say the MLE exists if the Gaussian log-likelihood over positive definite concentration matrices with zeros off the edges of $G$ attains its supremum.

1. If $G$ is chordal with maximal clique size $q$, the MLE exists with probability one when $n\ge q$ and with probability zero when $n<q$.
2. If $G$ is the cycle $C_p$ with $p\ge4$, the MLE exists with probability one when $n\ge3$, with probability strictly between $0$ and $1$ when $n=2$, and with probability zero when $n=1$.

## Expansion

Existence is equivalent to the sample covariance restricted to the diagonal and edges having a positive definite completion. For chordal graphs such a completion exists iff every clique block is positive definite, which gives the clique-size threshold. For cycles the completion problem reduces to conditions on the angles between the two-dimensional sample vectors, which Buhl analysed. A good expansion adds a page on positive definite matrix completion for chordal graphs and a page on the geometry of the cycle completion problem.

## Depends on

- [Dempster's covariance-selection MLE](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/gauss-log-lik-le-of-inv-eq-on-graph.md)
- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)

## Proof depends on

- [Dempster's covariance-selection MLE](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/gauss-log-lik-le-of-inv-eq-on-graph.md)
- [Explicit maximum likelihood estimate for decomposable Gaussian graphical models](explicit-mle-for-decomposable-gaussian-graphical-models.md)

## Sources

- C. Uhler, *Geometry of maximum likelihood estimation in Gaussian graphical models*, The Annals of Statistics 40(1):238-261, 2012. Sections 2-3 (existence of the MLE; chordal graphs and Buhl's result for cycles). <https://doi.org/10.1214/11-AOS957>
