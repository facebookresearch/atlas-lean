# Product over a finite set difference

Let $S\subseteq T$ be finite subsets of a type with decidable equality, let $M$ be a commutative monoid, and let $f$ map the index type to $M$. Then

$$
\left(\prod_{i\in T\setminus S}f(i)\right)\left(\prod_{i\in S}f(i)\right)=\prod_{i\in T}f(i).
$$

The empty product is the identity of $M$, including when $S=T$ or $S=\varnothing$.

## Sources

- Mathlib, [`Finset.prod_sdiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L192-L194).
