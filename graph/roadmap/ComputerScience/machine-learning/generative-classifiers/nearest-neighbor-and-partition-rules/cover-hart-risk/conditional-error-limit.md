# Limit of the conditional nearest neighbor error

Take the test pair $(X,Y)$ and independent training copies $(X_i,Y_i)$ from the mixture of $M\ge 2$ classes. Let $\mu$ be the feature law on the separable metric space $S$ and $p_j$ the posterior probability of class $j$. The common reference measure $\nu$ for the class densities $f_j$ is σ-finite for $M=2$ and a probability measure for $M>2$. Assume that for $\mu$-almost every $x$, either $\mu(\{x\})>0$ or all $f_j$ are continuous at $x$.

For $n\ge 1$, write $I_n$ for the least nearest neighbor index among the first $n$ training points and $Z_n=X_{I_n}$ for the corresponding feature. As $n$ tends to infinity, $p_j(Z_n)\to p_j(X)$ almost surely for every class $j$. The error probability conditional on the test feature and the nearest sample feature satisfies, almost surely,

$$
\Pr(Y_{I_n}\ne Y\mid X,Z_n)
=\sum_{i\ne j}p_i(X)p_j(Z_n)
\longrightarrow 1-\sum_{j=1}^M p_j(X)^2,
$$

where the first sum runs over ordered pairs of distinct classes.

## Depends on

- [Nearest neighbor risk for a mixture of classes](classification-risk.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Probability density function of a random variable](../../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Nearest Neighbor Index](../../../pac-learning/1-nearest-neighbor-rule/nearest-neighbor-index.md)
- [One Nearest Neighbor](../../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Almost sure convergence of the nearest neighbor](nearest-neighbor-convergence.md)
- [Joint law of a finite independent family of random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)

## Sources

- T. M. Cover and P. E. Hart, [*Nearest Neighbor Pattern Classification*](https://isl.stanford.edu/~cover/papers/transIT/0021cove.pdf), IEEE Transactions on Information Theory 13(1) (1967), 21–27, §IV, (4), p. 23, and §VI, (14)–(19), p. 24, for conditioning, atoms and posterior convergence; proof of the multiclass theorem, (30)–(31), p. 25, for the conditional error.
