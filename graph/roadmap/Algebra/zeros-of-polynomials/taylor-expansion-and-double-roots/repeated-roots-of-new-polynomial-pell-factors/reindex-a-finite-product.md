# Reindexing a finite product by a bijection

Let $S\subseteq I$ and $T\subseteq J$ be finite sets, $M$ a commutative monoid and $f:I\to M$, $g:J\to M$ functions. Suppose a map $b$ defined on the members of $S$ takes values in $T$, is injective and maps onto $T$. If $f(x)=g(b(x))$ for every $x\in S$, then

$$
\prod_{x\in S}f(x)=\prod_{y\in T}g(y).
$$

An empty product is the identity of $M$.

## Sources

- Mathlib, [`Finset.prod_bij`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean#L457-L460 "Finset.prod_bij").
