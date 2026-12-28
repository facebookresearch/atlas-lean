# Cardinalities of symmetric powers

For a finite type with $m$ elements and a natural number $k$, the number of unordered $k$-tuples with repetition is $M(m,k)$, the natural multichoose coefficient (`Nat.multichoose`). Its recursion is $M(m,0)=1$, $M(0,k+1)=0$, and $M(m+1,k+1)=M(m,k+1)+M(m+1,k)$.

## Idea

An unordered tuple records how often each kind occurs. This makes choosing a tuple equivalent to assigning nonnegative multiplicities with prescribed total.

## Statements

- [Multichoose counts multisets of fixed size](multichoose-counts-multisets-of-fixed-size.md) (`Sym.card_sym_eq_multichoose`)

## In Mathlib

- [`Sym.natCard_sym_eq_multichoose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Sym/NatCard.lean#L31 "Sym.natCard_sym_eq_multichoose") — Natural cardinality of a symmetric power.
- [`Sym2.ncard_mk_fiber`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Sym/Sym2/Card.lean#L53 "Sym2.ncard_mk_fiber") — Counting the ordered representatives of an unordered pair.
