# Envelope inequalities at an optimal choice

Let $X$ be an arbitrary set and $f : X \times [0,1] \to \mathbb{R}$. Put $V(t) = \sup_{x \in X} f(x,t)$, the [value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md), and $X^*(t) = \{x \in X : f(x,t) = V(t)\}$. Assume $V$ is finite on $[0, 1]$. The page assumes $V$ finite; the source's $V$ is the ordinary supremum. Fix $t \in [0,1]$ and $x^* \in X^*(t)$, and suppose the partial derivative $f_t(x^*,t)$ exists (one-sided at an endpoint). Then:

- if $t > 0$ and $V$ has a left derivative at $t$, then $V'(t-) \le f_t(x^*,t)$;
- if $t < 1$ and $V$ has a right derivative at $t$, then $V'(t+) \ge f_t(x^*,t)$;
- if $t \in (0,1)$ and $V$ is differentiable at $t$, then $V'(t) = f_t(x^*,t)$.

## Proof sketch

For every $t' \in [0,1]$, $f(x^*,t') - f(x^*,t) \le V(t') - V(t)$, because $f(x^*,t') \le V(t')$ and $f(x^*,t) = V(t)$. Divide by $t' - t$ and let $t' \to t$ from the right and from the left.

## Depends on

- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 2, Theorem 1 (p. 585).
