# The resultant vanishes when both degrees fall short

Let $R$ be a [commutative ring with identity](../../../rings-and-fields/commutative-ring-with-identity.md) and $f,g\in R[X]$ two [polynomials](../polynomial-ring.md). Write $d(h)$ for the degree of a nonzero polynomial $h$, with $d(0)=0$. For nonnegative integers $m,n$, if $d(f) < m$ and $d(g) < n$, then the [resultant](resultant-as-a-sylvester-determinant.md) satisfies

$$
\operatorname{Res}_{m,n}(f,g)=0.
$$

## Sources

- Pinned Mathlib: [Polynomial.resultant_eq_zero_of_lt_lt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L347 "Polynomial.resultant_eq_zero_of_lt_lt") and the degree convention [Polynomial.natDegree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L51 "Polynomial.natDegree").
