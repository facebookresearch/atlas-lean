# Strict functors of strict omega-categories

Let $X$ and $Y$ be [strict $\omega$-categories](strict-omega-categories.md). A *strict functor* $F \colon X \to Y$ is a [map of globular sets](globular-sets.md) with

$$
F(1_x) = 1_{F(x)}, \qquad F(y \circ_p x) = F(y) \circ_p F(x)
$$

for every cell $x$, and for all $0 \le p < n$ and $x, y \in X_n$ with $t_p(x) = s_p(y)$.

Strict functors compose dimension by dimension, and strict $\omega$-categories with strict functors form a category. For $m \ge 0$, strict functors of strict $m$-categories are defined in the same way with cells of dimensions $0, \dots, m$ only, and strict $m$-categories with them form a category.

## Depends on

- [Category](../../../categories-and-functors/category.md)
- [Globular sets](globular-sets.md)
- [Strict omega-categories and strict n-categories](strict-omega-categories.md)

## Proof depends on

None.

## Expansion

A good expansion first finds the locator of the definition in Section 1.4 of Leinster's book and compares it with the one above, then gives the category of strict $\omega$-categories and strict functors and, for each $m$, the category of strict $m$-categories.

## Sources

- T. Leinster, *Higher Operads, Higher Categories*, Cambridge University Press, 2004, Section 1.4 (not read; unverified).
