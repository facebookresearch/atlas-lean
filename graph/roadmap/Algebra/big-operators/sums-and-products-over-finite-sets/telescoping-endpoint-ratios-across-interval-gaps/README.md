# Telescoping endpoint ratios across interval gaps

Let $F$ be a finite set of $k$ endpoint pairs in a linear order, let $a,b$ be boundary points, and let $g$ take values in a commutative group. Sort the pairs lexicographically. Insert a gap from $a$ to the first left endpoint, one from each right endpoint to the next left endpoint, and one from the last right endpoint to $b$; if $F$ is empty there is just the gap $(a,b)$. Multiply $g(v)/g(u)$ over the gaps $(u,v)$ and over the original pairs. The result is $g(b)/g(a)$.

## Idea

Each internal endpoint occurs once as a numerator and once as a denominator. The argument uses formal pairs: even a reversed gap contributes the ratio needed for cancellation.

## Statements

- [Telescoping endpoint ratios across interval gaps](statement.md) — `Finset.prod_intervalGapsWithin_mul_prod_eq_div`.
