# Reindexing a finite sum by a bijection

Let $S\subseteq X$ and $T\subseteq Y$ be finite sets, and let $M$ be a commutative additive monoid. Suppose $p:X\to Y$ restricts to a bijection from $S$ onto $T$. If $f:X\to M$ and $g:Y\to M$ satisfy $f(x)=g(p(x))$ for every $x\in S$, then

$$
\sum_{x\in S} f(x)=\sum_{y\in T} g(y).
$$

For empty index sets both sums are $0$.

## Sources

- The mathlib Community, *mathlib4*, [`Finset.sum_nbij`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean#L493-L503), the additive form of `Finset.prod_nbij`.
