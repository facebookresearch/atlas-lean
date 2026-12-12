# Agnostic active learning algorithm A2 is consistent with exponential label savings

The $A^2$ algorithm is an active learner that remains correct under arbitrary label noise, never needs many more labels than passive learning, and uses exponentially fewer labels for thresholds and linear separators at low noise.

Let $C$ be a class of classifiers of VC dimension $d$ satisfying the measurability conditions of the source, $P_{XY}$ any distribution, $\nu = \inf_{h \in C}\operatorname{er}(h)$ the optimal error in $C$, and $\varepsilon, \delta \in (0, 1/2)$. The learner draws unlabeled points from $P_X$ and may request their labels.

**Theorem (Balcan-Beygelzimer-Langford).** With probability at least $1 - \delta$, the $A^2$ algorithm returns $\hat h \in C$ with $\operatorname{er}(\hat h) \le \nu + \varepsilon$, for every $P_{XY}$ (no noise assumption). Its number of label requests is never more than a constant factor (times logarithmic terms) above that of passive empirical risk minimization, $O(\varepsilon^{-2}(d\log(1/\varepsilon) + \log(1/\delta)))$. If $X = [0,1]$, $C$ is the class of thresholds, $P_X$ is arbitrary and $\nu < \varepsilon/16$, then $A^2$ uses $O\big(\log(1/\varepsilon)\log(\log(1/\varepsilon)/\delta)\big)$ labels; for homogeneous linear separators in $\mathbb{R}^n$ with $P_X$ uniform on the unit sphere and $\nu$ below a small constant times $\varepsilon/\sqrt{n}$, it uses $O\big(n^2\log(1/\varepsilon)\log(n/\delta)\big)$-type label counts up to lower-order factors, as specified in the source.

## Expansion

$A^2$ proceeds in rounds, sampling only from the current region of disagreement of the surviving hypotheses, estimating error differences on that region with VC-type confidence bounds, and eliminating hypotheses whose lower confidence bound exceeds the smallest upper bound. Correctness follows because the optimal hypothesis is never eliminated on the high-probability event; the label savings come from the shrinking mass of the disagreement region, which for thresholds halves each round. A good expansion adds pages for the elimination rule with conditional confidence intervals and the shrinkage analysis for thresholds and homogeneous separators.

## Depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)
- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Uniform convergence implies ERM is an agnostic PAC learner](../uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md)

## Sources

- Maria-Florina Balcan, Alina Beygelzimer, John Langford, *Agnostic active learning*, Journal of Computer and System Sciences 75(1) (2009), Theorems 2-4 (correctness, fallback and exponential improvements for thresholds and linear separators). <https://doi.org/10.1016/j.jcss.2008.07.003>
