# Products over a finite family of fibers

Let S be finite and let T(a) be a finite set for each a. For a commutative-monoid-valued function of the dependent pair (a,b), the product over pairs with a in S and b in T(a) equals the product over a in S of the products over b in T(a).

## Idea

The outer index partitions the pairs into disjoint fibers. Commutativity permits evaluating each fiber first.

## Statements

- [Products over a finite family of fibers](statement.md) — `Finset.prod_sigma`.

## In Mathlib

- [Reindexing a product over all choices of coordinates — `Finset.prod_univ_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Pi.lean#L34 "Finset.prod_univ_pi")
- [Changing a product index along a bijection on its preimage — `Finset.prod_preimage_of_bij`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Preimage.lean#L41 "Finset.prod_preimage_of_bij")
