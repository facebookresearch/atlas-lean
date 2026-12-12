# Direct-sum coordinates preserve convolution

Let $A$ be a unital semiring and $M$ an additive monoid with decidable equality. Neither multiplication in $A$ nor addition in $M$ need be commutative. Identify the coordinates of a finite formal sum in $A[M]$ with a member of $\bigoplus_{m\in M} A$ by the map $T(\sum_m a_m[m])=(a_m)_m$. Equip the direct sum with the **graded** product: a coefficient $a$ in slot $m$ times a coefficient $b$ in slot $n$ contributes $ab$ in slot $m+n$. Then for $x,y\in A[M]$,

$$T(xy)=T(x)T(y).$$

The product on the right is not componentwise multiplication.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AddMonoidAlgebra.toDirectSum_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/ToDirectSum.lean#L149 "AddMonoidAlgebra.toDirectSum_mul").
