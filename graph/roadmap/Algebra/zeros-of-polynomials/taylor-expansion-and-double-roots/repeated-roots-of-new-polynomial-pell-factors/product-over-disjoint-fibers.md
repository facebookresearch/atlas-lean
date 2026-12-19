# Product over a finite disjoint union

Let $I$ and $J$ be types, with decidable equality on $I$. Let $S\subseteq J$ be finite and let $T_j\subseteq I$ be finite for each $j\in J$. Assume that $T_j$ and $T_k$ are disjoint for distinct $j,k\in S$. For any function $f:I\to M$ to a commutative monoid $M$,

$$
\prod_{x\in\bigcup_{j\in S}T_j} f(x)=\prod_{j\in S}\prod_{x\in T_j} f(x).
$$

An empty product is the identity of $M$.

## Sources

- Mathlib, [`Finset.prod_biUnion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L230-L231 "Finset.prod_biUnion").
