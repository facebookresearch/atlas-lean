# Disagreement-coefficient bounds on the label complexity of active learning

Disagreement-based active learning needs a number of label requests proportional to the disagreement coefficient times the VC dimension times $\log(1/\varepsilon)$ under bounded noise, exponentially fewer than passive learning.

Let $C$ be a class of classifiers $X \to \{-1,+1\}$ of VC dimension $d$ with measurable disagreement regions, $P_{XY}$ a distribution with marginal $P$, $h^\star$ a minimizer of $\operatorname{er}(h) = P_{XY}(h(X) \ne Y)$ over $C$ (assumed to exist), $B(h^\star, r) = \{h \in C : P(h \ne h^\star) \le r\}$ and $\operatorname{DIS}(V) = \{x : \exists h, h' \in V, h(x) \ne h'(x)\}$. The disagreement coefficient is

$$
\theta = \max\Big\{1, \sup_{r > 0} \frac{P(\operatorname{DIS}(B(h^\star, r)))}{r}\Big\} \in [1, \infty].
$$

Assume Tsybakov's noise condition: there are $\mu > 0$ and $\kappa \ge 1$ with $P(h \ne h^\star) \le \mu(\operatorname{er}(h) - \operatorname{er}(h^\star))^{1/\kappa}$ for all $h \in C$.

**Theorem (Hanneke).** If $\theta < \infty$, a disagreement-based active learner outputs, for $\varepsilon \in (0, 1/e)$ and $\delta \in (0, 1/e)$, a classifier $\hat h$ with $\operatorname{er}(\hat h) - \operatorname{er}(h^\star) \le \varepsilon$ with probability at least $1 - \delta$ after a number of label requests at most

$$
C_{\mu,\kappa}\, \theta\, \Big(d\log\theta + \log\frac{\log(1/\varepsilon)}{\delta}\Big) \cdot \begin{cases} \log(1/\varepsilon), & \kappa = 1, \\ \varepsilon^{2/\kappa - 2}, & \kappa > 1, \end{cases}
$$

up to logarithmic factors in $1/\varepsilon$ as in the source, where $C_{\mu,\kappa}$ depends only on $\mu$ and $\kappa$.

## Expansion

The algorithm maintains a version space of candidates consistent (up to an empirical-error tolerance) with requested labels and only requests labels in the region of disagreement. Under the noise condition, after each epoch the surviving candidates lie in a ball $B(h^\star, r)$ with $r$ halving, and the label budget per epoch is proportional to $P(\operatorname{DIS}(B(h^\star, r))) \le \theta r$ times a VC-type uniform deviation term relative to $r$. Summing over $O(\log(1/\varepsilon))$ epochs gives the bound. A good expansion adds pages for the disagreement region, the disagreement coefficient and localized uniform convergence for the conditional distribution on the disagreement region.

## Depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)
- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Bernstein class condition for fast excess-risk rates](../../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bernstein-class-condition.md)

## Sources

- Steve Hanneke, *Rates of convergence in active learning*, Annals of Statistics 39(1) (2011), Section 3, main label-complexity theorems for disagreement-based active learning under Tsybakov noise. <https://doi.org/10.1214/10-aos843>
