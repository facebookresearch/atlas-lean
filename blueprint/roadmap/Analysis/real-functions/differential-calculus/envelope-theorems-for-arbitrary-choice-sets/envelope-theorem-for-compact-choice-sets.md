# Envelope theorem for compact choice sets

Let $X$ be a nonempty compact topological space and $f : X \times [0,1] \to \mathbb{R}$ with $f(\cdot,t)$ upper semicontinuous on $X$ for every $t$, and suppose the derivative $f_t(x,t)$ in $t$ exists at every $(x,t)$ and is continuous on $X \times [0,1]$. Let $V(t) = \sup_{x \in X} f(x,t)$ be the [value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md) and $X^*(t) = \{x : f(x,t) = V(t)\}$. Then:

1. $V$ is absolutely continuous, and $V(t) = V(0) + \int_0^t f_t(x^*(s),s)\,ds$ for every selection $x^*(s) \in X^*(s)$;
2. $V'(t+) = \max_{x \in X^*(t)} f_t(x,t)$ for every $t \in [0,1)$, and $V'(t-) = \min_{x \in X^*(t)} f_t(x,t)$ for every $t \in (0,1]$;
3. $V$ is differentiable at $t \in (0,1)$ if and only if $\{f_t(x,t) : x \in X^*(t)\}$ is a single number, and then $V'(t) = f_t(x,t)$ for every $x \in X^*(t)$.

A version of this result is due to Danskin (1967).

## Proof sketch

Upper semicontinuity on a compact space makes each $X^*(t)$ nonempty and compact. The continuous $|f_t|$ is bounded on the compact $X \times [0,1]$, so the integral envelope formula gives item 1. Continuity of $f_t$ on the compact product makes the slopes equicontinuous, hence the family equidifferentiable, so the directional-derivative theorem applies. Berge's maximum theorem bounds the limits of $f_t(x^*(t),t_0)$ by $\max_{X^*(t_0)} f_t(\cdot,t_0)$, and the envelope inequalities give the reverse bound, which yields item 2; item 3 follows.

The proof uses a form of Berge's maximum theorem for item 2, an external prerequisite: limits of $f_t(x^*(t),t_0)$ along selections are bounded by $\max_{X^*(t_0)} f_t(\cdot,t_0)$. The Mathlib declaration [IsCompact.continuous_sSup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Compact.lean#L504 "IsCompact.continuous_sSup") gives continuity of the maximum value only.

## Depends on

- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Integral envelope formula under an integrable bound](integral-envelope-formula-under-an-integrable-bound.md)
- [Directional derivatives of the value function under equidifferentiability](directional-derivatives-of-the-value-function-under-equidifferentiability.md)
- [Equicontinuous slopes give equidifferentiability](equicontinuous-slopes-give-equidifferentiability.md)
- [Envelope inequalities at an optimal choice](envelope-inequalities-at-an-optimal-choice.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.3, Corollary 4 with its proof (pp. 592–593).
