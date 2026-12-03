# Integral envelope formula under an integrable bound

Let $X$ be an arbitrary set and $f : X \times [0,1] \to \mathbb{R}$, with [value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md) $V(t) = \sup_{x \in X} f(x,t)$ and $X^*(t) = \{x \in X : f(x,t) = V(t)\}$; $V$ is assumed finite. Under the integrable bound below, finiteness at one point gives finiteness everywhere, and the assumption is needed: $X = \mathbb{N}$ with $f(x,t) = x$ satisfies every other hypothesis and has $V \equiv \infty$. Suppose that $f(x,\cdot)$ is absolutely continuous on $[0,1]$ for every $x \in X$, so that its derivative $f_t(x,t)$ in $t$ exists for almost every $t$, and that some integrable $b : [0,1] \to \mathbb{R}_{\ge 0}$ satisfies $|f_t(x,t)| \le b(t)$ for all $x \in X$ and almost all $t \in [0,1]$. Then:

1. $V$ is absolutely continuous on $[0,1]$.
2. If moreover $f(x,\cdot)$ is differentiable on $[0,1]$ for every $x \in X$, and $X^*(t) \neq \varnothing$ for almost every $t \in [0,1]$, then for every selection $x^*(t) \in X^*(t)$ (defined for almost every $t$) and every $t \in [0,1]$,

    $$V(t) = V(0) + \int_0^t f_t(x^*(s), s)\,ds.$$

The integrable bound cannot be dropped: for $X = (0,\infty)$ and $f(x,t) = g(t/x)$ with $g(z) = z e^{-z}$ the hypotheses fail only through the bound, and $V$ is discontinuous at $0$. The last step of the proof is the fundamental theorem of calculus for absolutely continuous functions.

## Proof sketch

For $t' < t''$,

$$
|V(t'') - V(t')| \le \sup_x |f(x,t'') - f(x,t')| \le \int_{t'}^{t''} b,
$$

which gives absolute continuity. Then $V$ is differentiable almost everywhere and, by the fundamental theorem of calculus for absolutely continuous functions, $V(t) - V(0)$ is the integral of $V'$ over $[0,t]$; at almost every point where $V$ is differentiable and $X^*(s) \neq \varnothing$, the derivative is $f_t(x^*(s),s)$ by the envelope inequalities.

## Depends on

- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Envelope inequalities at an optimal choice](envelope-inequalities-at-an-optimal-choice.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 2, Theorem 2 (p. 586) and Example 1 (p. 587).
