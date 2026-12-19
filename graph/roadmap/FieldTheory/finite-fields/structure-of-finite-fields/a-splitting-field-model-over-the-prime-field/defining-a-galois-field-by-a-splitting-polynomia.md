# Defining a Galois field by a splitting polynomial

For a prime natural number $p$ and a natural number $n$, the chosen Galois field is the splitting field of $X^{p^n}-X$ over $\mathbb Z/p\mathbb Z$. A splitting field is generated over the coefficient field by the roots, and the polynomial splits there. The definition includes $n=0$; it does not assert a cardinality of $p^n$ in that case. The chosen splitting field is taken in the lowest type universe.

Source: Mathlib, [GaloisField](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/GaloisField.lean#L67 "GaloisField").
