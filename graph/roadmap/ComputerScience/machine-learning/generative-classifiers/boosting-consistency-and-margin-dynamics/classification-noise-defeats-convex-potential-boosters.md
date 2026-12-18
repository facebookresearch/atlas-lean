# Random classification noise defeats all convex potential boosters

For every boosting algorithm that greedily minimizes a convex potential of the margins, some simple learnable distribution with random label noise drives its accuracy to one half.

**Theorem (Long–Servedio).** Let $\phi:\mathbb R\to\mathbb R$ be a convex, nonincreasing, differentiable potential with $\phi'(0)<0$ and $\lim_{z\to\infty}\phi(z)=0$ (for example $e^{-z}$ or $\log(1+e^{-z})$), and consider any boosting algorithm that at each stage adds the base classifier and step size most reducing the empirical potential $\sum_i\phi(y_iF(x_i))$, or that outputs a global minimizer of this potential over linear combinations. Then for every noise rate $\eta\in(0,1/2)$ there is a distribution $D$ on $\mathbb R^2\times\{-1,1\}$ and a base class of two coordinate classifiers such that:

1. some halfspace (indeed one base classifier combination) has error $0$ on the noise-free $D$;
2. when labels are flipped independently with probability $\eta$, the booster's final classifier has error $1/2$ on the noise-free $D$, for all sufficiently large sample sizes.

## Expansion

Construct a distribution with three types of examples (a large-margin point, puller points and penalizer points) and two base features. Show that with random label noise, the convex potential's minimizer over the two coefficients is driven by the noisy large-margin examples to a direction misclassifying half the mass. Verify that greedy stagewise minimization and global minimization both converge to that direction, for every convex potential satisfying the assumptions.

## Depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Statistical-query learning implies noise-tolerant PAC learning](../../pac-learning/statistical-query-learning-implies-noise-tolerant-pac-learni.md)

## Proof depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Statistical-query learning implies noise-tolerant PAC learning](../../pac-learning/statistical-query-learning-implies-noise-tolerant-pac-learni.md)

## Sources

- P. M. Long and R. A. Servedio, *Random classification noise defeats all convex potential boosters*, Machine Learning 78(3) (2010), main theorem. <https://doi.org/10.1007/s10994-009-5165-z>
