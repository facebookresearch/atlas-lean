# A smooth loss eliciting the real mean is a Bregman divergence

Let $F:\mathbb R^2\to[0,\infty)$ be of class $C^1$, so both first partial derivatives are continuous on $\mathbb R^2$. Assume $F(x,x)=0$ for every $x\in\mathbb R$. The first argument is the observation and the second is the prediction.

Assume that for every law of a real random variable $X$ with finite mean $m=\mathbb E X$ and finite $\mathbb E F(X,y)$ for all $y\in\mathbb R$, one has

$$
\mathbb E F(X,m)<\mathbb E F(X,y)\qquad(y\in\mathbb R,\ y\ne m).
$$

Then a single strictly convex differentiable function $\phi:\mathbb R\to\mathbb R$ represents the loss for all $x,y\in\mathbb R$:

$$
F(x,y)=\phi(x)-\phi(y)-\phi'(y)(x-y).
$$

## Depends on

- [Fréchet differentiability at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Partial derivative along a coordinate axis](../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Convex and strictly convex functions](../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Proof depends on

- [Two-point mean optimality determines the prediction derivative](two-point-loss-derivative.md)
- [Derivative of an interval integral at the upper endpoint](../../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Integral of a derivative on an ordered interval](../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- Integration by parts on a bounded real interval.
- [First-order characterization of convexity](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/convex-on-iff-forall-add-fderiv-le.md)

## Related topics

- [Bregman Mean Minimizer](../../../../../Probability/not-yet-classified/part-17/integral-bregman-mean-le.md)

## Sources

- A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, [*Clustering with Bregman Divergences*](https://www.jmlr.org/papers/volume6/banerjee05b/banerjee05b.pdf), Journal of Machine Learning Research 6 (2005), Appendix B, Theorem 10, equation (27) and proof (pp. 1742–1743) for the hypothesis and representation.
- Theorem 10 credits A. Banerjee, X. Guo and H. Wang, [*On the optimality of conditional expectation as a Bregman predictor*](https://doi.org/10.1109/TIT.2005.850145), IEEE Transactions on Information Theory 51(7) (2005), §§II–III (not read; unverified).
- Mathlib, [`intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L108-L117), for integration by parts after (29).
