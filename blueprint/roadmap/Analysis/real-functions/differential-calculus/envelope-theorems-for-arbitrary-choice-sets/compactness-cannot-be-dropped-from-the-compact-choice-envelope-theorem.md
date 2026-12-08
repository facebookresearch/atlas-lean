# Compactness cannot be dropped from the compact-choice envelope theorem

Let $X = \{0\} \cup (\tfrac12, 1] \subset \mathbb{R}$ with the Euclidean topology, and $f(x,t) = -(t-x)^2$ for $x \in (\tfrac12,1]$, $f(0,t) = \tfrac12 - t$, for $t \in [0,1]$. Then $f(\cdot,t)$ is continuous and $f_t$ is continuous on $X \times [0,1]$, but $X$ is not compact. Every $X^*(t)$ is a singleton: $X^*(t) = \{0\}$ and $V(t) = \tfrac12 - t$ for $t \le \tfrac12$, and $X^*(t) = \{t\}$ and $V(t) = 0$ for $t > \tfrac12$. Yet $V$ is not differentiable at $t = \tfrac12$: $V'(\tfrac12+) = 0$, while $\max_{x \in X^*(1/2)} f_t(x,\tfrac12) = f_t(0,\tfrac12) = -1$. So items 2 and 3 of the [envelope theorem for compact choice sets](envelope-theorem-for-compact-choice-sets.md) fail without compactness.

## Proof sketch

For $t \le \tfrac12$ the point $0$ gives $\tfrac12 - t \ge 0 > -(t-x)^2$ for $x > \tfrac12$; for $t > \tfrac12$ the point $x = t$ gives $0 > \tfrac12 - t$. The derivatives are $f_t(x,t) = 2(x - t)$ for $x > \tfrac12$ and $f_t(0,t) = -1$, continuous because $0$ is isolated in $X$.

## Depends on

- [Envelope theorem for compact choice sets](envelope-theorem-for-compact-choice-sets.md)
- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.3, Example 3 (p. 593).
