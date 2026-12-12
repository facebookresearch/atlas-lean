# Closed-form maximum likelihood estimate in decomposable log-linear models

In a decomposable log-linear model the maximum likelihood estimate of a contingency table is explicit: the product of the empirical clique margins divided by the product of the empirical separator margins.

**Theorem (explicit MLE in decomposable models).** Let $G$ be a decomposable graph on a finite set $V$ with cliques $C_1,\dots,C_k$ in a perfect ordering and separators $S_2,\dots,S_k$, and let $n(x)$ be the cell counts of a table on $\prod_{v\in V}\mathcal X_v$ from $n\ge1$ i.i.d. observations, with marginal counts $n(x_A)=\sum_{y:\,y_A=x_A}n(y)$. Consider the graphical log-linear model of all strictly positive laws on the table that factorize over the cliques of $G$. If $n(x_{C_i})>0$ for every $i$ and every $x_{C_i}$, the maximum likelihood estimate exists, is unique, and equals

$$
\hat p(x)=\frac{\prod_{i=1}^{k}n(x_{C_i})/n}{\prod_{i=2}^{k}n(x_{S_i})/n}.
$$

Its clique margins equal the empirical clique margins.

## Expansion

The likelihood equations of a log-linear model require the fitted margins on the generating class to match the observed margins. For a decomposable class the clique-separator formula produces a law with exactly these margins that factorizes over the cliques, so by uniqueness of the solution of the likelihood equations it is the estimate. A good expansion states the likelihood equations for hierarchical log-linear models, the existence condition in terms of positive margins, and reuses the clique-separator factorization page.

## Depends on

- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)
- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)
- [Clique-separator factorization of laws Markov to a decomposable graph](clique-separator-factorization-on-decomposable-graphs.md)

## Proof depends on

- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)
- [Clique-separator factorization of laws Markov to a decomposable graph](clique-separator-factorization-on-decomposable-graphs.md)
- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/exponential-families/log-partition.md)

## Sources

- J. N. Darroch, S. L. Lauritzen, T. P. Speed, *Markov fields and log-linear interaction models for contingency tables*, The Annals of Statistics 8(3):522-539, 1980. Section 4 (decomposable models and their explicit maximum likelihood estimates). <https://doi.org/10.1214/aos/1176345006>
- S. L. Lauritzen, *Graphical Models*, Oxford Statistical Science Series 17, Clarendon Press, Oxford, 1996. Section 4.4 (decomposable models). <https://doi.org/10.1093/oso/9780198522195.001.0001>
