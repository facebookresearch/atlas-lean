# Envelope theorems on the reduced choice set

Let $X$ be a set and $f : X \times [0,1] \to \mathbb{R}$, with [value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md) $V(t) = \sup_{x \in X} f(x,t)$ and $X^*(t) = \{x \in X : f(x,t) = V(t)\}$, and suppose $X^*(t) \neq \varnothing$ for every $t \in [0,1]$. Put $X^*([0,1]) = \bigcup_{s \in [0,1]} X^*(s)$. Then:

1. the restriction of $f$ to $X^*([0,1]) \times [0,1]$ has the same value function $V$ and the same optimal choice sets $X^*(t)$;
2. consequently the [integral envelope formula](integral-envelope-formula-under-an-integrable-bound.md) and the [directional-derivative formulas](directional-derivatives-of-the-value-function-under-equidifferentiability.md) hold for $f$ whenever their hypotheses on the family $\{f(x,\cdot)\}$ hold for $x \in X^*([0,1])$ only.

## Proof sketch

For each $t$, an optimal $x \in X^*(t)$ lies in $X^*([0,1])$, so the supremum over the smaller set is still $V(t)$ and the maximizers are unchanged.

## Depends on

- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)

## Proof depends on

- [Integral envelope formula under an integrable bound](integral-envelope-formula-under-an-integrable-bound.md)
- [Directional derivatives of the value function under equidifferentiability](directional-derivatives-of-the-value-function-under-equidifferentiability.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 2, closing paragraph (p. 589); nonemptiness of $X^*(t)$ is assumed as the section allows (footnote 8, p. 585).
