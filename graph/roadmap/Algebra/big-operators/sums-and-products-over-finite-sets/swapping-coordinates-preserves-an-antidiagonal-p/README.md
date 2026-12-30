# Swapping coordinates preserves an antidiagonal product

Let $M$ be a commutative monoid, $f:\mathbb N\times\mathbb N\to M$, and $n$ a natural number. Multiplying $f(j,i)$ over all ordered pairs of natural numbers with $i+j=n$ gives the same element of $M$ as multiplying $f(i,j)$ over those pairs. No symmetry assumption on $f$ is made.

## Idea

For $n=2$ the swap exchanges $(0,2)$ and $(2,0)$ and leaves $(1,1)$ in place. In general it is a permutation of the entire index set. Commutativity, not equality between the two individual function values, lets us reorder the factors.

Source: Mathlib, [`Finset.Nat.prod_antidiagonal_swap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/NatAntidiagonal.lean#L37 "Finset.Nat.prod_antidiagonal_swap").

## Statements

- [Swapping coordinates preserves an antidiagonal product](statement.md)
