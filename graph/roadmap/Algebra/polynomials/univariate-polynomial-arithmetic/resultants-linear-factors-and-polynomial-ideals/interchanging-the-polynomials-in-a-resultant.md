# Interchanging the polynomials in a resultant

Let $R$ be a [commutative ring with identity](../../../rings-and-fields/commutative-ring-with-identity.md), let $f,g\in R[X]$ be [polynomials](../polynomial-ring.md), and let $m,n$ be nonnegative integers. Interchanging both the polynomials and their sizes in the [resultant](resultant-as-a-sylvester-determinant.md) gives

$$
\operatorname{Res}_{m,n}(f,g)=(-1)^{mn}\operatorname{Res}_{n,m}(g,f).
$$

The sizes need not equal or even bound the degrees. Either polynomial may be zero.

## Sources

- Pinned Mathlib: [Polynomial.resultant_comm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L149 "Polynomial.resultant_comm").
