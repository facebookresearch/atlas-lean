# Enumeration of natural-number pairs with prescribed sum

For a natural number $n$, the list antidiagonal is the list of ordered pairs $(i,n-i)$ obtained by taking $i=0,1,\ldots,n$ in increasing order, with subtraction in the natural numbers.

## Idea

At total three the list runs from $(0,3)$ to $(3,0)$. The first coordinate records the position in this enumeration; forgetting order gives the same collection of pairs without multiplicities greater than one.

## Statements

- [Enumeration of natural-number pairs with prescribed sum](enumeration-of-natural-number-pairs-with-prescri.md) (`List.Nat.antidiagonal`)

## In Mathlib

- [`Finset.Nat.antidiagonal_eq_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/NatAntidiagonal.lean#L47 "Finset.Nat.antidiagonal_eq_map") — The finite-set representation is the image of the same enumeration.
- [`Multiset.Nat.antidiagonal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Multiset/NatAntidiagonal.lean#L34 "Multiset.Nat.antidiagonal") — The multiset version forgets only the order of this same list.
