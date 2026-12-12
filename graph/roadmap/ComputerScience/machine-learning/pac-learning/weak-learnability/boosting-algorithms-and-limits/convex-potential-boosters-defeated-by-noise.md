# Random classification noise defeats all convex potential boosters

Long and Servedio proved that every boosting algorithm that minimizes a convex potential over linear combinations of base classifiers can be driven to error one half by random classification noise, even when a noise-free target is a large-margin combination of the base classifiers.

**Theorem (Long–Servedio, 2010).** Let $\phi : \mathbb{R} \to [0, \infty)$ be convex, nonincreasing and differentiable with $\phi'(0) < 0$ and $\lim_{z \to \infty}\phi(z) = 0$ (as for the exponential and logistic losses). For a finite set $\mathcal{H}$ of base classifiers $h : X \to \{-1, 1\}$ and a distribution $P$ on $X \times \{-1, 1\}$, a convex potential booster outputs $\mathrm{sign}(F)$ for $F = \sum_{h \in \mathcal{H}}\alpha_h h$ with $\alpha_h \in \mathbb{R}$ minimizing (or, if the infimum is not attained, along any minimizing sequence of) $\mathbb{E}_P\,\phi(yF(x))$. For every such $\phi$ and every noise rate $0 < \eta < 1/2$ there are a domain $X$ with an explicit finite distribution $D$, a set $\mathcal{H}$ of base classifiers and a target $f(x) = \mathrm{sign}\bigl(\sum_h \beta_h h(x)\bigr)$ that classifies every point of $D$'s support with margin at least a positive constant, such that, when labels are drawn as $f(x)$ flipped independently with probability $\eta$, every minimizer of the population potential (and every limit of minimizing sequences) yields $\mathrm{sign}(F)$ with $\Pr_{x \sim D}[\mathrm{sign}(F(x)) \ne f(x)] = 1/2$.

## Expansion

The construction uses a distribution on three types of points: a large-margin point on which all base classifiers agree with the target, and two kinds of puller and penalizer points weighted so that, under noise, the convex potential prefers increasing the coefficient of one base classifier that is correct on the large-margin point but wrong on half of the mass. Because $\phi$ is convex with $\phi'(0) < 0$, the noisy examples on the large-margin point contribute a gradient that is outweighed by the penalizer terms only when the coefficients are balanced in the wrong way; Long and Servedio choose the masses as functions of $\phi$ and $\eta$ so that the first-order optimality conditions force the minimizer to misclassify exactly half of the distribution.

Key unstated prerequisites needed before this node is ready for formalization:

- Convex potential boosting as minimization of $\mathbb{E}\,\phi(yF(x))$ over linear combinations of base classifiers.
- Random classification noise and its effect on population potentials.
- First-order optimality conditions for the population potential on a finite distribution.

## Depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)

## Proof depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [Classification calibration of convex margin surrogates](../../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Sources

- P. M. Long and R. A. Servedio, "Random classification noise defeats all convex potential boosters", Machine Learning 78(3) (2010), 287–304, [doi:10.1007/s10994-009-5165-z](https://doi.org/10.1007/s10994-009-5165-z) (main theorem).
