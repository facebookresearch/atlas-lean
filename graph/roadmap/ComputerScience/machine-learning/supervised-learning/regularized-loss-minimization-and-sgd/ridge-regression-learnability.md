# Learnability by ridge regression

Let $E$ be a real inner product space and let examples $z$ carry features $\phi(z) \in E$ with $\|\phi(z)\| \le 1$ and labels $y(z) \in [-1, 1]$. Let $\ell(w, z) = \frac12(\langle w, \phi(z)\rangle - y(z))^2$ be the squared loss and $A$ a ridge regression rule, minimizing $L_S(w) + r\|w\|^2$ over all of $E$. For $\varepsilon \in (0,1)$, $B > 0$, $r = \varepsilon/(3B^2)$ and $m \ge 150B^2/\varepsilon^2$ i.i.d. examples from any distribution $D$ (with integrable losses of the outputs),

$$
\mathbb{E}_{S}\big[L_D(A(S))\big] \le L_D(w) + \varepsilon \quad \text{for every } w \text{ with } \|w\| \le B.
$$

## Proof sketch

The squared loss is convex and nonnegative in $w$ with derivative $(\langle w, \phi\rangle - y)\langle \phi, \cdot\rangle$, which is $\|\phi\|^2 \le 1$-Lipschitz, and $\ell(0,z) = y^2/2 \le 1$. Apply the smooth-loss oracle inequality with $\beta = 1$ and $K = E$.

## Depends on

- [Ridge objective](../least-squares-ridge-and-lasso-regression/ridge.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [Squared loss](../bayes-estimators-for-squared-and-absolute-loss/sq-loss.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Stability and oracle inequality of RLM for smooth nonnegative losses](smooth-loss-rlm-stability-and-oracle-inequality.md)

## Related topics

- [Convex-smooth-bounded learning problems](../../pac-learning/learnability-of-convex-problems/convex-smooth-bounded-learning.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 ([authors' copy](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf)), §13.1.1, equation (13.3) and Theorem 13.1 for Euclidean ridge regression; §13.4, Corollary 13.11 for the smooth loss bound.
