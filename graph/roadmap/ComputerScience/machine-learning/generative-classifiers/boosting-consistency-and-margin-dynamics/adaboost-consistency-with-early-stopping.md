# AdaBoost is universally consistent with early stopping

AdaBoost stopped after $n^{1-\varepsilon}$ rounds is strongly Bayes consistent whenever the base class has finite VC dimension and its span is rich enough.

**Theorem (Bartlett–Traskin).** Let $(X,Y)\in\mathcal X\times\{-1,1\}$ and let $\mathcal H$ be a class of $\{-1,1\}$-valued base classifiers with finite VC dimension, such that the infimum of the exponential risk $\mathbb E\,e^{-YF(X)}$ over the linear span of $\mathcal H$ equals its infimum over all measurable $F$. Let $F_t$ be the AdaBoost combination after $t$ rounds on $n$ i.i.d. samples (each round adding a base classifier with exact minimization of weighted error). If the number of rounds is $t_n=n^{1-\varepsilon}$ for some $\varepsilon\in(0,1)$, then

$$
L(\operatorname{sign}F_{t_n})\to L^*\qquad\text{almost surely},
$$

for every distribution of $(X,Y)$ satisfying the span condition.

## Expansion

Bound the growth of the $\ell^1$-norm of AdaBoost's coefficients after $t$ rounds and use it to control a clipped version of $F_t$ by uniform convergence over scaled convex hulls of $\mathcal H$. Show that the empirical exponential risk of AdaBoost after $t_n$ rounds approaches the infimum over a slowly growing $\ell^1$-ball, by a numerical convergence analysis of AdaBoost. Transfer exponential-risk consistency to 0–1 consistency through classification calibration of the exponential loss.

## Depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Weak learnability implies PAC learnability via boosting](../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [AdaBoost minimizes exponential loss whose population minimizer is half the log-odds](exponential-loss-population-minimizer-half-log-odds.md)

## Proof depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Weak learnability implies PAC learnability via boosting](../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [AdaBoost minimizes exponential loss whose population minimizer is half the log-odds](exponential-loss-population-minimizer-half-log-odds.md)

## Sources

- P. L. Bartlett and M. Traskin, *AdaBoost is consistent*, Journal of Machine Learning Research 8 (2007), main theorem. [https://jmlr.org/papers/v8/bartlett07b.html](https://jmlr.org/papers/v8/bartlett07b.html)
