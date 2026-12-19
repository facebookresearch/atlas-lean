# Stability of regularized loss minimization

Consider a learning problem with hypotheses $w \in \mathbb{R}^d$ and a loss $\ell(w, z)$ that is convex and
$\rho$-Lipschitz in $w$ for every example $z$. For $\lambda > 0$ and a sample $S$ of $m \ge 1$ examples, let
$A(S) = \arg\min_w \big(L_S(w) + \lambda\|w\|^2\big)$, which exists and is unique because the objective is strongly
convex. Then $A$ is on-average-replace-one-stable with rate $2\rho^2/(\lambda m)$, and for every $w^*$,

$$\mathbb{E}_S[L_\mathcal{D}(A(S))] \le L_\mathcal{D}(w^*) + \lambda\|w^*\|^2 + \frac{2\rho^2}{\lambda m}.$$

In particular, if $\rho > 0$, $B > 0$, $\|w^*\| \le B$ and $\lambda = \frac{\rho}{B}\sqrt{2/m}$, then
$\mathbb{E}_S[L_\mathcal{D}(A(S))] \le L_\mathcal{D}(w^*) + \rho B\sqrt{8/m}$.

## Depends on

- [Expected risk](risk.md)
- [Empirical risk](empirical-risk.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [On-average replace-one stability](algorithmic-stability/on-average-replace-one-stability.md)

## Proof depends on

- [Finite sums of convex functions are convex](../../../Analysis/convex-analysis-and-variations/convex-functions/convex-on-finset-sum.md)
- [Strong Convex On half sq dist](../../../Analysis/convex-analysis-and-variations/convex-functions/uniformly-and-strongly-convex-functions/strong-convex-on-half-sq-dist.md)
- [Strong Convex On add convex On](../../../Analysis/convex-analysis-and-variations/convex-functions/uniformly-and-strongly-convex-functions/strong-convex-on-add-convex-on.md)
- [Expected generalization gap as a replace-one difference](../algorithmic-stability/integral-risk-sub-empirical-risk-eq.md)
- [The empirical risk is an unbiased estimate of the population risk](pac-bayes-bounds/integral-empirical-risk-pi.md)

## Related topics

- [Convex-Lipschitz-bounded learning problems](../pac-learning/learnability-of-convex-problems/convex-lipschitz-bounded-learning.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §13.2, Theorem 13.2, §13.3, Lemma 13.5 and Corollary 13.6, and §13.4, equation (13.16) and Corollaries 13.8 and 13.9. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
