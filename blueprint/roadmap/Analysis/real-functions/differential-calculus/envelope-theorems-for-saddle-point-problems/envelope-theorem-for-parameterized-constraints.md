# Envelope theorem for parameterized constraints

Let $X$ be a convex compact subset of a normed linear space, $f : X \times [0,1] \to \mathbb{R}$ and $g = (g_1,\dots,g_k) : X \times [0,1] \to \mathbb{R}^k$ continuous on $X \times [0,1]$ and concave in $x$, with derivatives $f_t$ and $g_t$ in $t$ existing everywhere and continuous in $(x,t)$, and suppose some $\hat x \in X$ has $g_i(\hat x, t) > 0$ for all $i$ and all $t \in [0,1]$. Let

$$V(t) = \sup\{f(x,t) : x \in X,\ g(x,t) \ge 0\}, \qquad L(x,y,t) = f(x,t) + \sum_{i=1}^k y_i\, g_i(x,t) \quad (y \in \mathbb{R}^k_{\ge 0}),$$

let $X^*(t)$ be the set of maximizers of the constrained problem and

$$
Y^*(t) = \operatorname{Argmin}_{y \in \mathbb{R}^k_{\ge 0}} \sup_{x \in X} L(x,y,t)
$$

the set of solutions of the dual problem, and write $L_t$ for the derivative of $L$ in $t$. Then:

1. $V$ is absolutely continuous, and $V(t) = V(0) + \int_0^t L_t(x^*(s), y^*(s), s)\,ds$ for every selection $(x^*(s), y^*(s)) \in X^*(s) \times Y^*(s)$;
2. $V'(t+) = \max_{x \in X^*(t)} \min_{y \in Y^*(t)} L_t(x,y,t)$ $= \min_{y \in Y^*(t)} \max_{x \in X^*(t)} L_t(x,y,t)$ for $t < 1$, and $V'(t-) = \min_{x \in X^*(t)} \max_{y \in Y^*(t)} L_t(x,y,t)$ $= \max_{y \in Y^*(t)} \min_{x \in X^*(t)} L_t(x,y,t)$ for $t > 0$;
3. in particular, if $k = 1$, $f(x,t) = f(x)$ and $g(x,t) = h(x) + t$, then $V'(t+) = \min Y^*(t)$ and $V'(t-) = \max Y^*(t)$: the multiplier is the price of the constraint.

Continuity of $f$ and $g$ is taken jointly in $(x,t)$, as the appeal to the compact saddle-point result requires.

## Proof sketch

Under the stated concavity and the interior point $\hat x$, the constrained problem is the saddle-point problem of $L$ on $X \times \mathbb{R}^k_{\ge 0}$, with saddle set $X^*(t) \times Y^*(t)$ and saddle value $V(t)$. From $V(t) \ge L(\hat x, y^*, t) \ge f(\hat x,t) + y_i^* g_i(\hat x,t)$, every multiplier satisfies $y_i^* \le \bar y_i = \sup_t (V(t) - f(\hat x,t))/g_i(\hat x,t)$ $< \infty$, so $\mathbb{R}^k_{\ge 0}$ may be replaced by the compact box $\prod_i [0,\bar y_i]$. Both saddle-point results then apply; compact subsets of a normed space are metrizable and separable, so they have countable bases.

The Lagrangian representation comes from the existing duality pages after a sign translation: maximizing the concave $f$ subject to $g \ge 0$ is minimizing the convex $-f$ subject to $-g \le 0$ on the convex domain $X$. The primal value is finite because $f$ is continuous on the compact $X$, and $\hat x$ is a Slater point. [Saddle points of the Lagrangian](../../../convex-analysis-and-variations/lagrange-duality/saddle-points-of-the-lagrangian.md) identifies saddle points of the Lagrangian with pairs of primal and dual optimal solutions with zero duality gap. [Lagrange multipliers under Slater's condition](../../../convex-analysis-and-variations/lagrange-duality/exists-multiplier-of-slater.md) supplies a multiplier whose dual value is at least the primal value, which closes the gap.

## Depends on

- [Saddle sets and the saddle value](saddle-sets-and-the-saddle-value.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [Integral envelope formula for saddle values](integral-envelope-formula-for-saddle-values.md)
- [Directional derivatives of saddle values on compact sets](directional-derivatives-of-saddle-values-on-compact-sets.md)
- [Saddle points of the Lagrangian](../../../convex-analysis-and-variations/lagrange-duality/saddle-points-of-the-lagrangian.md)
- [Lagrange multipliers under Slater's condition](../../../convex-analysis-and-variations/lagrange-duality/exists-multiplier-of-slater.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.5, Corollary 5 with its proof and the following remark (pp. 597–598); the source quotes the Lagrangian saddle-point representation from Luenberger (1969) and Rockafellar (1970).
