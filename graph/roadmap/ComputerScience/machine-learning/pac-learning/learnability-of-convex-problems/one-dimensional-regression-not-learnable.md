# One-dimensional linear regression is not agnostic PAC learnable by deterministic learners

Consider the convex learning problem with $H = \mathbb{R}$, examples $(x,y) \in Z = \mathbb{R}^2$
and squared loss $\ell(w,(x,y)) = (wx-y)^2$. For a distribution $D$ on $Z$, write
$L_D(w) = \mathbb{E}_{(x,y)\sim D}[(wx-y)^2]$.

For every integer $m \ge 1$ and every deterministic learner $A : Z^m \to H$, there is a
probability distribution $D$ supported on at most two examples such that, for a sample $S$ of
$m$ independent draws from $D$,

$$
\Pr_{S\sim D^m}\!\left[L_D(A(S)) > \min_{w\in H} L_D(w) + \frac{1}{100}\right]
\ge \frac{99}{100}.
$$

Thus no deterministic learner achieves the agnostic PAC guarantee even at accuracy $1/100$
and failure probability $1/2$. The probabilities and risks here are finite sums over the support.

## Depends on

- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Squared loss](../../supervised-learning/bayes-estimators-for-squared-and-absolute-loss/sq-loss.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Fixed-sample agnostic PAC learner for a general loss](../agnostic-pac-learning/is-agnostic-paclearner-for.md)
- [Agnostic PAC learnability for a general loss](../agnostic-pac-learning/is-agnostic-paclearnable.md)

## Proof depends on

- [Expectation of a finitely supported distribution](../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-eq-sum-of-finite-support.md)
- [Quadratic lower bound for $\log(1 - x)$](../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/neg-add-sq-le-log-one-sub.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 ([authors' copy](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf)), §12.2, Example 12.7 for convexity and Example 12.8 including footnote 1 (pp. 164 to 165) for the deterministic lower bound; §3.2, equation (3.3) and Definition 3.4 for risk and agnostic PAC learning.
