# Finite products with an extra index

Let $S$ be a finite subset of a type $A$, let $M$ be a commutative monoid, and let $f:\mathrm{Option}\,A\to M$. The option type $\mathrm{Option}\,A$ has one value $\mathrm{some}(a)$ per $a\in A$ and an extra value $\mathrm{none}$. The product over the indices $\mathrm{some}(a)$ for $a\in S$ together with $\mathrm{none}$ is $f(\mathrm{none})\prod_{a\in S} f(\mathrm{some}(a))$.

Source: Mathlib, [`Finset.prod_insertNone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Option.lean#L30 "Finset.prod_insertNone").
