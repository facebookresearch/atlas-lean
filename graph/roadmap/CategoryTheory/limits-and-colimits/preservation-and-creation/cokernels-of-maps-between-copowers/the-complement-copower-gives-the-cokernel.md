# The complement copower gives the cokernel

Let $C$ have zero morphisms, fix an object $R$ and a function $f:A\to B$, and write $R^{(S)}$ for the coproduct of one copy of $R$ for each element of $S$. Assume these coproducts exist for $S=A,B$ and $B\setminus f(A)$. The map $R^{(A)}\to R^{(B)}$ sends the summand at $a$ into the one at $f(a)$. Its cokernel is exhibited by the arrow $R^{(B)}\to R^{(B\setminus f(A))}$ that is zero on summands in $f(A)$ and the corresponding coproduct injection on all other summands.

Source: Mathlib, [`CategoryTheory.Limits.isColimitSigmaConstCokernelCofork`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/SigmaConst.lean#L90 "CategoryTheory.Limits.isColimitSigmaConstCokernelCofork").
