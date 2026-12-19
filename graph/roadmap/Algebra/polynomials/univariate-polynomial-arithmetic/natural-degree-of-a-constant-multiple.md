# Left multiplication by a constant does not increase natural degree

Let $A$ be a semiring with identity, not necessarily commutative. Write $C(a)$ for the constant polynomial with value $a\in A$. The natural degree of a nonzero polynomial is the largest exponent of a nonzero coefficient, and the natural degree of zero is zero. For every $f\in A[X]$,

$$
\operatorname{natDegree}(C(a)f)\le \operatorname{natDegree}(f).
$$

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.natDegree_C_mul_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Lemmas.lean#L88-L89), with [`Polynomial.natDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L50-L52) for the convention at zero.
