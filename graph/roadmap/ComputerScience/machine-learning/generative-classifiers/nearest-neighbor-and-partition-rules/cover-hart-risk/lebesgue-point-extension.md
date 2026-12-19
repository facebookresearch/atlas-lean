# Nearest neighbor risk under posterior regularity

Consider independent, identically distributed test and training pairs with a feature in a separable metric space $(S,d)$ and a label in $\{1,\ldots,M\}$, $M\ge 2$. Let $\mu$ be the feature law and $p_j(x)$ a measurable version of the probability of label $j$ given feature $x$. Use the first sample index among nearest neighbors.

The question is how to obtain the limit $R=\mathbb E\left[1-\sum_{j=1}^M p_j(X)^2\right]$ of the nearest neighbor risk, and with it the bounds $R^*\le R\le R^*\left(2-\frac{M}{M-1}R^*\right)$ in terms of the Bayes risk $R^*$ for 0-1 loss, from regularity of the posteriors rather than of class densities. For comparison, the [Cover-Hart bounds on the asymptotic nearest neighbor risk](asymptotic-risk-bounds.md) give the same conclusion under continuity of the class densities; that theorem does not supply the posterior-only case. The two cases of interest are continuity of all $p_j$ at $\mu$-almost every point and the following Lebesgue point condition. For $\mu$-almost every $x$, every closed ball $B_r(x)=\{z:d(x,z)\le r\}$ of radius $r>0$ has positive mass and, for each $j$,

$$
\lim_{r\downarrow 0}\frac{1}{\mu(B_r(x))}
\int_{B_r(x)}|p_j(z)-p_j(x)|\,d\mu(z)=0.
$$

## Expansion

The two regularity conditions need separate arguments.

- Continuous posteriors: the [almost sure convergence of the nearest neighbor](nearest-neighbor-convergence.md) gives $p_j(Z_n)\to p_j(X)$ almost surely for each class $j$, where $Z_n$ is the selected nearest feature. A good expansion states the resulting limit of the conditional error and then integrates over the test feature.
- Lebesgue points: the cited results give no almost sure convergence of $p_j(Z_n)$ here. The route is an $L^1$ statement for each bounded coordinate $p_j$ under least-index ties, $\mathbb E\,|p_j(Z_n)-p_j(x)|\to 0$ for $\mu$-almost every fixed test feature $x$, followed by a finite sum over ordered pairs of classes and integration over the test feature. A good expansion gives the nearest neighbor characterization of Lebesgue points for bounded measurable functions (Cesari and Colomboni, Corollary 1) its own page.
- The cited theorem of Cesari and Colomboni treats binary labels only. It does not by itself give the multiclass risk limit, nor almost sure convergence of the posteriors at the nearest feature. A settling source, or a page for each missing step, is needed before this node can be completed.

## Depends on

- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Nearest Neighbor Index](../../../pac-learning/1-nearest-neighbor-rule/nearest-neighbor-index.md)
- [One Nearest Neighbor](../../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [The 0-1 loss](../../../supervised-learning/bayes-classifier/zero-one-loss.md)
- [The Bayes risk for the 0-1 loss](../../../supervised-learning/bayes-classifier/bayes-risk-zero-one-loss.md)

## Proof depends on

- [Almost sure convergence of the nearest neighbor](nearest-neighbor-convergence.md)
- [Cover-Hart pointwise bound for posterior probabilities](posterior-error-bound.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Sources

- T. M. Cover and P. E. Hart, [*Nearest Neighbor Pattern Classification*](https://isl.stanford.edu/~cover/papers/transIT/0021cove.pdf), IEEE Transactions on Information Theory 13(1) (1967), 21–27, §VI, (13) and (29), pp. 24–25, for the bounds under the class-density hypotheses.
- T. R. Cesari and R. Colomboni, [*A Nearest Neighbor Characterization of Lebesgue Points in Metric Measure Spaces*](https://arxiv.org/pdf/2007.03937v4), arXiv:2007.03937v4 (2021), §2.1, Definition 1, p. 4, for Lebesgue points; §2.4, (16), pp. 19–20, §2.5, Corollary 1, p. 23, and §5, Definition 10 and Theorem 8, pp. 29 and 32, for tie-breaking, the characterization and the binary case. Journal edition: [*Mathematical Statistics and Learning* 3(1) (2020), 71–112](https://doi.org/10.4171/msl/19) (not read; unverified).
- Further reference: L. Devroye, L. Györfi and G. Lugosi, [*A Probabilistic Theory of Pattern Recognition*](https://doi.org/10.1007/978-1-4612-0711-5), Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 5 (not read; unverified).
