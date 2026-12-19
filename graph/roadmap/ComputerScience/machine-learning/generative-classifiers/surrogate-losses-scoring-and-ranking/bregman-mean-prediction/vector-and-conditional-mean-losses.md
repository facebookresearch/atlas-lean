# Bregman prediction for general vector laws and conditional means

Which smooth losses make the mean the unique best prediction for every admissible vector law, and when does the same characterisation hold for conditional means?

The domain of interest is a convex set $S\subseteq\mathbb R^d$ with nonempty interior $V$. Observations lie in $S$ and predictions in $V$. Consider continuous losses $F:S\times V\to[0,\infty)$ that vanish on the diagonal in $V$ and have continuous second partial derivatives in the prediction. The unconditional comparison concerns integrable $X$ with $\mathbb E X\in V$ and $\mathbb E F(X,y)<\infty$ for each $y\in V$.

## Expansion

- Extend the finite-law risk identity and uniqueness result to general laws, specifying the integrability assumptions on the strictly convex generator.
- Determine the hypotheses under which universal mean optimality forces a Bregman representation in several variables, including the treatment of observations on the boundary of $S$.
- For a sub-σ-field $\mathcal G$, specify when the coordinatewise conditional mean $\mathbb E[X\mid\mathcal G]$ lies in $V$ almost surely and uniquely minimises expected loss up to almost sure equality among $\mathcal G$-measurable predictions in $V$.
- State the converse with explicit quantification over laws and sub-σ-fields.

## Depends on

- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Partial derivative along a coordinate axis](../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Convex and strictly convex functions](../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None.

## Related topics

- [The mean uniquely minimises Bregman risk for a finite law](finite-bregman-mean.md)
- [A smooth loss eliciting the real mean is a Bregman divergence](scalar-mean-loss-converse.md)

## Sources

- For the vector and conditional questions: A. Banerjee, X. Guo and H. Wang, [*On the optimality of conditional expectation as a Bregman predictor*](https://doi.org/10.1109/TIT.2005.850145), IEEE Transactions on Information Theory 51(7) (2005), §§II–III (not read; unverified).
- A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, [*Clustering with Bregman Divergences*](https://www.jmlr.org/papers/volume6/banerjee05b/banerjee05b.pdf), Journal of Machine Learning Research 6 (2005), §3.1, Proposition 1 (pp. 1710–1711) for the finite-law case; Appendix B, Theorem 10 (pp. 1742–1743) for the scalar converse and Theorem 11 (p. 1743) for the question on the whole Euclidean space.
