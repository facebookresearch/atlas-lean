# Integral condition for equilibrium utility in a mechanism

An agent of type $t \in [0,1]$ has utility $f(x,t)$ over outcomes $x \in Y$. A mechanism with message set $M$ and outcome function $h : M \to Y$ offers the menu $X = h(M) \subseteq Y$; the agent's equilibrium utility is $V(t) = \sup_{x \in X} f(x,t)$, his equilibrium outcomes are $X^*(t) = \{x \in X : f(x,t) = V(t)\}$, and a choice rule $x^* : [0,1] \to Y$ is implemented by the mechanism if $x^*(t) \in X^*(t)$ for every $t$. Suppose that $f(x,\cdot)$ is differentiable and absolutely continuous on $[0,1]$ for every $x \in Y$, with derivative $f_t(x,t)$, and that $t \mapsto \sup_{x \in Y} |f_t(x,t)|$ is integrable on $[0,1]$. Then in every mechanism that implements a choice rule $x^*$, the agent's equilibrium utility satisfies

$$V(t) = V(0) + \int_0^t f_t(x^*(s), s)\,ds \qquad (t \in [0,1]).$$

So the choice rule determines the equilibrium utility up to the constant $V(0)$, whatever the mechanism.

## Proof sketch

Apply the integral envelope formula to the menu $X \subseteq Y$, with the integrable bound $b(t) = \sup_{x \in Y} |f_t(x,t)|$; implementation makes every $X^*(t)$ nonempty, so $V$ is finite.

## Depends on

- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Integral envelope formula under an integrable bound](integral-envelope-formula-under-an-integrable-bound.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.1, Corollary 1 (p. 589).
