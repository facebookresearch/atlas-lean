# Integral envelope formula for saddle values

Let $X$, $Y$, $f : X \times Y \times [0,1] \to \mathbb{R}$, $X^*(t)$, $Y^*(t)$ and $V(t) = \sup_x \inf_y f(x,y,t)$ be as in [saddle sets and the saddle value](saddle-sets-and-the-saddle-value.md). Suppose that $f(x,y,\cdot)$ is absolutely continuous on $[0,1]$ for every $(x,y)$, with derivative $f_t(x,y,t)$ where it exists, that $X^*(t) \times Y^*(t) \neq \varnothing$ for almost every $t \in [0,1]$, and that some integrable $b : [0,1] \to \mathbb{R}_{\ge 0}$ satisfies $|f_t(x,y,t)| \le b(t)$ for all $(x,y)$ and almost every $t$. Then:

1. $V$ is absolutely continuous on $[0,1]$.
2. If moreover $X$ and $Y$ are topological spaces with countable bases, $f_t(x,y,t)$ is continuous in $x$ and in $y$ separately, and the family $\{f(x,y,\cdot)\}_{(x,y) \in X \times Y}$ is [equidifferentiable](../envelope-theorems-for-arbitrary-choice-sets/directional-derivatives-of-the-value-function-under-equidifferentiability.md) at every point of $[0,1]$, then for every selection $(x^*(t), y^*(t)) \in X^*(t) \times Y^*(t)$,

    $$V(t) = V(0) + \int_0^t f_t(x^*(s), y^*(s), s)\,ds \qquad (t \in [0,1]).$$

## Proof sketch

Item 1 applies the absolute-continuity part of the integral envelope formula twice, first to $y \mapsto -f$ for each $x$ (dropping the $x$ with $\inf_y f \equiv -\infty$) and then to the supremum over $x$; a saddle point at some $t$ makes $V$ finite. For item 2, the countable bases make the set of isolated points of the graph of the selection countable, so at almost every $t_0$ the selection point is a limit of selection points $(t_k, x_k, y_k)$ with $t_k \to t_0$ from one side; the saddle inequalities sandwich $(V(t_k) - V(t_0))/(t_k - t_0)$ between difference quotients of $f(x_0, y_k, \cdot)$ and $f(x_k, y_0, \cdot)$, and equidifferentiability with continuity of $f_t$ in $x$ and $y$ gives $V'(t_0) = f_t(x^*(t_0), y^*(t_0), t_0)$.

## Depends on

- [Saddle sets and the saddle value](saddle-sets-and-the-saddle-value.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Directional derivatives of the value function under equidifferentiability](../envelope-theorems-for-arbitrary-choice-sets/directional-derivatives-of-the-value-function-under-equidifferentiability.md)

## Proof depends on

- [Integral envelope formula under an integrable bound](../envelope-theorems-for-arbitrary-choice-sets/integral-envelope-formula-under-an-integrable-bound.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.4, Theorem 4 with its proof (pp. 594–595).
