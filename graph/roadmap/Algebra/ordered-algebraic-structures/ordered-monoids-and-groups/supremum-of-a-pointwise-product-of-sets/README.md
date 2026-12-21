# Supremum of a pointwise product of sets

Let $G$ be a group with a conditionally complete lattice order: nonempty sets bounded above have suprema, and dually for infima. Assume multiplication on both sides preserves order. For nonempty bounded-above subsets $S,T\subseteq G$, the supremum of the set of products $st$ for $s\in S,t\in T$ is $(\sup S)(\sup T)$.

## Idea

Multiplication by a fixed group element has an order-preserving inverse. Taking suprema first along one variable and then along the other therefore gives the same upper bound as taking the supremum of all products.

## Statements

- [Supremum of a pointwise product of sets](statement.md) — `csSup_mul`.

## In Mathlib

- [The product of two least upper bounds is a least upper bound of the pointwise product when left and right translations are monotone — `IsLUB.mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Pointwise/Bounds.lean#L128 "IsLUB.mul")
