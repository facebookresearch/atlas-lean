# Products over a finite family of fibers

Let $S$ be a finite set, and for each $a\in S$ let $T(a)$ be a finite set. Let $f$ take each pair $(a,b)$ with $b\in T(a)$ to a commutative monoid. The product of $f(a,b)$ over all these pairs equals $\prod_{a\in S}\bigl(\prod_{b\in T(a)}f(a,b)\bigr)$.

## Idea

The outer index partitions the pairs into disjoint fibers. Commutativity permits evaluating each fiber first. The reindexing lemmas below handle a related step: replacing the index set by an equivalent description without changing the product.

## Statements

- [Products over a finite family of fibers](statement.md) — `Finset.prod_sigma`.

## In Mathlib

- [Reindexing a product over all choices of coordinates — `Finset.prod_univ_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Pi.lean#L34 "Finset.prod_univ_pi")
- [Changing a product index along a bijection on its preimage — `Finset.prod_preimage_of_bij`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Preimage.lean#L41 "Finset.prod_preimage_of_bij")
