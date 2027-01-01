# Finite products with an extra index

Let $S$ be a finite subset of a type $A$, let $M$ be a commutative monoid, and let $f:\mathrm{Option}\,A\to M$. The option type $\mathrm{Option}\,A$ has one value $\mathrm{some}(a)$ per $a\in A$ and an extra value $\mathrm{none}$. The product over the indices $\mathrm{some}(a)$ for $a\in S$ together with $\mathrm{none}$ is $f(\mathrm{none})\prod_{a\in S} f(\mathrm{some}(a))$.

## Idea

The extra index is distinct from every original index, so there is always exactly one extra factor, even when the original set is empty.

## Statements

- [Finite products with an extra index](statement.md) — `Finset.prod_insertNone`.
