# The coefficient-family equivalence as an algebra isomorphism

Let $R$ be a commutative semiring with identity, $A$ a unital semiring with an $R$-algebra structure, and $M$ a monoid written additively. Assume equality in $M$ is decidable and that for each $a\in A$ one can decide whether $a\ne0$. The coefficient-family correspondence is an $R$-algebra isomorphism

$$A[M]\ \cong_R\ \bigoplus_{m\in M} A,\qquad \sum_m a_m[m]\longmapsto(a_m)_m.$$

The right side is the direct sum with convolution: coefficients in slots $m,n$ multiply in $A$ in the given order and contribute to slot $m+n$. A scalar from $R$ acts through its given image in $A$. Neither $A$ nor $M$ is required to be commutative.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [addMonoidAlgebraAlgEquivDirectSum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/ToDirectSum.lean#L251 "addMonoidAlgebraAlgEquivDirectSum").
