# Strict omega-categories and strict n-categories

A *strict $\omega$-category* is a [globular set](globular-sets.md) $X$ with the following operations.

- *Composition.* For integers $0 \le p < n$ and $x, y \in X_n$ with $t_p(x) = s_p(y)$, a cell $y \circ_p x \in X_n$.
- *Identities.* For $n \ge 0$ and $x \in X_n$, a cell $1_x \in X_{n+1}$. For $x \in X_p$ and $n \ge p$, write $1^n_x \in X_n$ for the cell obtained from $x$ by forming identities $n - p$ times, so $1^p_x = x$ and $1^{p+1}_x = 1_x$.

They satisfy the following axioms, for all cells for which the left-hand sides are defined.

1. *Boundaries.* $s(1_x) = x = t(1_x)$. If $p = n - 1$, then $s(y \circ_p x) = s(x)$ and $t(y \circ_p x) = t(y)$. If $p < n - 1$, then $s(y \circ_p x) = s(y) \circ_p s(x)$ and $t(y \circ_p x) = t(y) \circ_p t(x)$.
2. *Associativity.* $(z \circ_p y) \circ_p x = z \circ_p (y \circ_p x)$.
3. *Units.* $1^n_{t_p(x)} \circ_p x = x = x \circ_p 1^n_{s_p(x)}$ for $x \in X_n$ and $p < n$.
4. *Interchange of compositions.* For $q < p < n$ and $x, x', y, y' \in X_n$ with $t_p(x) = s_p(x')$, $t_p(y) = s_p(y')$, $t_q(x) = s_q(y)$ and $t_q(x') = s_q(y')$,

    $$
    (y' \circ_p y) \circ_q (x' \circ_p x) = (y' \circ_q x') \circ_p (y \circ_q x).
    $$

5. *Interchange with identities.* $1_y \circ_p 1_x = 1_{y \circ_p x}$ for $x, y \in X_n$ with $p < n$ and $t_p(x) = s_p(y)$.

For $m \ge 0$ a *strict $m$-category* is an $m$-globular set with the same operations and axioms in dimensions up to $m$. A strict $0$-category is a set and a strict $1$-category is a small category.

The associativity, unit and interchange laws are equalities of cells; no coherence cells are part of the structure.

## Depends on

- [Globular sets](globular-sets.md)
- [Category](../../../categories-and-functors/category.md), for strict $1$-categories

## Proof depends on

None.

## Expansion

A good expansion first compares the axioms with Definition 1.4.8 of Leinster's book, then gives a page for the comparison of strict $2$-categories in this sense with small [strict bicategories](../bicategorical-prerequisites/strict-bicategories.md), and a page for the presentation of strict $m$-categories by iterated enrichment in sets.

## Sources

- T. Leinster, *Higher Operads, Higher Categories*, Cambridge University Press, 2004, Section 1.4, Definition 1.4.8 (not read; unverified).
