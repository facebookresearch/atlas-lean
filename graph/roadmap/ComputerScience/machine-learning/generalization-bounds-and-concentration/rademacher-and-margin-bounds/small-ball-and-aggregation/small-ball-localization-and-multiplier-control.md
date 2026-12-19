# Small-ball localization and multiplier control

Consider squared loss for a random pair $(X,Y)$ with $X$ of law $\mu$ and $Y$ real and square-integrable.
Let $\mathcal F$ be a nonempty closed convex class of real predictors in $L^2(\mu)$, and let $f^*$ be its unique
population risk minimizer. Use measurable functions for sample evaluation and pointwise convex combinations.
For $f\in\mathcal F$ and $N\ge1$ independent copies $(X_i,Y_i)$ of $(X,Y)$ write $d_i=f(X_i)-f^*(X_i)$ and
$\xi_i=f^*(X_i)-Y_i$. The terms to compare in the empirical excess risk are

$$
Q_N(f)=\frac1N\sum_{i=1}^N d_i^2,\qquad M_N(f)=\frac2N\sum_{i=1}^N\xi_i d_i.
$$

Fix $\tau>0$ and suppose that

$$
q=Q_{\mathcal F-\mathcal F}(2\tau)
=\inf_{f,g\in\mathcal F}\mathbb P\bigl(|f(X)-g(X)|\ge 2\tau\|f-g\|_{L^2(\mu)}\bigr)>0.
$$

This infimum includes the zero difference. For $0<\delta<1$ and $0<\gamma<\tau^2q/16$, the scales to compare are
$\beta_N^*(\tau q/16)$ and $\alpha_N^*(\gamma,\delta/4)$. The aim is to bound the $L^2(\mu)$ distance
of any empirical minimizer from $f^*$ without a uniform bound on the predictors or the response.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)
- [Empirical risk minimizer](../../../pac-learning/empirical-risk-minimization/is-erm.md)
- [Mendelson's small-ball condition](mendelson-small-ball-condition.md)
- [Quadratic and multiplier decomposition of squared excess risk](quadratic-and-multiplier-excess-risk-decomposition.md)
- [Mendelson's quadratic radius](mendelson-quadratic-radius.md)
- [Mendelson's multiplier radius](mendelson-multiplier-radius.md)

## Proof depends on

- [Rademacher bound above the quadratic radius](mendelson-radii-above-the-quadratic-threshold.md)
- [Uniform small-ball count on the unit sphere](uniform-small-ball-count-on-the-unit-sphere.md)
- [Exclusion of empirical minimizers by positive excess loss](exclude-empirical-minimizers-by-excess-loss.md)
- [Taylor lower bound for empirical excess loss](smooth-loss-empirical-taylor-bound.md)

## Expansion

- The empirical excess loss is $Q_N(f)+M_N(f)$, with the factor $2$ kept in $M_N$. Convexity of $\mathcal F$ and optimality of $f^*$ give $\mathbb E[\xi d]\ge0$ for $\xi=f^*(X)-Y$ and $d=f(X)-f^*(X)$, so $M_N(f)\ge 2\bigl(\frac1N\sum_{i=1}^N\xi_id_i-\mathbb E[\xi d]\bigr)$. It therefore suffices to bound the lower tail of the centered multiplier process: show $Q_N(f)>2\bigl(\mathbb E[\xi d]-\frac1N\sum_{i=1}^N\xi_id_i\bigr)$ on the sphere $\|f-f^*\|_2=r$, then pass to positive empirical excess loss outside it by radial scaling.
- Apply the uniform count to normalized differences at a fixed radius strictly above $\beta_N^*(\tau q/16)$ to bound the quadratic term from below.
- State separately a uniform second-moment condition on the products $\xi d$ over the class. Square integrability of $\xi$ and $d$ makes $\xi d$ integrable but need not give it a finite second moment. Under that condition, specify the deviation threshold at which symmetrization in probability passes from the quantile of the signed multiplier process to the lower tail of the centered process, and derive explicitly the resulting error radius and failure probability.
- Track the complexity conventions. The quadratic radius uses extended expectation: an infinite expected supremum rules out that candidate scale. The multiplier radius tests a probability, not the mean of its supremum. The linked [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md) page sets an infinite supremum and a non-integrable expectation to $0$, which can change the radius, so use it only where the supremum is integrable.
- Identify assumptions on the class and finite moments of order $p>2$ under which chaining bounds the multiplier radius.
- For smooth strongly convex losses, combine the Taylor lower bound with control of the multiplier weighted by the derivative of the loss.

## Sources

- S. Mendelson, [*Learning without Concentration*](https://proceedings.mlr.press/v35/mendelson14.pdf), COLT 2014, PMLR 35, §2, PDF pp. 4–5 (scales and estimation problem), §4, pp. 8–9 (excess risk), and §7, pp. 12–13 (other losses).
- S. Mendelson, *Learning without Concentration*, [arXiv:1401.0304v2](https://arxiv.org/pdf/1401.0304v2) (2014), Definition 2.1, p. 9, (2.2) and the following display, p. 11, (3.1), Assumption 3.1 and Theorem 3.1, pp. 12–14 (setup and parameters); §5, pp. 20–24 (localization).
- S. Mendelson, [*Learning without concentration*](https://doi.org/10.1145/2699439), Journal of the ACM 62(3) (2015), Article 21, pp. 1–25, Definition 2.1, Equation (2.2) and Theorem 3.1 (not read; unverified).
- S. Mendelson, *Learning without Concentration for General Loss Functions*, [arXiv:1410.3192v1](https://arxiv.org/pdf/1410.3192v1) (2014), §2, pp. 16–19 (loss decomposition), Definition 5.1 and (5.1), pp. 35–36 (second-moment scale and symmetrization), and (5.4), p. 39 (radial reduction).
- S. Mendelson, [*Learning without concentration for general loss functions*](https://doi.org/10.1007/s00440-017-0784-y), Probability Theory and Related Fields 171 (2018), pp. 459–502, Theorem 1.9 (not read; unverified).
