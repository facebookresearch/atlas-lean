# Number of multisets of a fixed size

Let $A$ be a finite set with $n$ elements and $k\ge0$ an integer. The number of multisets of size $k$ with entries in $A$ is $\binom{n+k-1}{k}$, where subtraction in the upper index is truncated at zero. Thus for $n=k=0$ the formula counts the one empty multiset.

## Sources

- Mathlib: [Sym.card_sym_eq_choose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Sym/Card.lean#L112 "Sym.card_sym_eq_choose").
