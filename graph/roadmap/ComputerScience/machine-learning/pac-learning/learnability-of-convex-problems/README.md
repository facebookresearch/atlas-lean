# Learnability of convex learning problems

Convex-Lipschitz-bounded and convex-smooth-bounded learning problems and their learnability by regularized loss minimization and stochastic gradient descent.

- [Convex-Lipschitz-bounded learning problems](convex-lipschitz-bounded-learning.md)
- [Convex-smooth-bounded learning problems](convex-smooth-bounded-learning.md)
- [One-dimensional linear regression is not agnostic PAC learnable by deterministic learners](one-dimensional-regression-not-learnable.md)
- [SGD rates and learnability of convex-Lipschitz-bounded problems](sgd-rates-and-learnability-of-convex-lipschitz-bounded-probl.md)

## Related topics

For regularized loss minimization, the expected-risk guarantees compare the learner with hypotheses of norm at most $B$:

- [Stability and oracle inequality of Tikhonov-regularized loss minimization](../../supervised-learning/regularized-loss-minimization-and-sgd/tikhonov-rlm-stability-and-oracle-inequality.md) for Lipschitz losses.
- [Stability and oracle inequality of RLM for smooth nonnegative losses](../../supervised-learning/regularized-loss-minimization-and-sgd/smooth-loss-rlm-stability-and-oracle-inequality.md) for smooth losses with loss at zero at most one.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 ([authors' copy](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf)), §12.2, Example 12.8 and Definitions 12.12 and 12.13; §13.4, Corollaries 13.9 to 13.11 for regularized loss minimization; §14.5.1, Corollary 14.12 for stochastic gradient descent.
