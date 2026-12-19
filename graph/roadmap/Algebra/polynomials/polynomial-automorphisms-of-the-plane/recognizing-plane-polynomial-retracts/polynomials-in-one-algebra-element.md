# Polynomials in a single algebra element

Let $R$ be a commutative semiring with identity and $A$ a semiring with identity equipped with an $R$-algebra structure. For $p\in A$, write $R[p]$ for the smallest $R$-subalgebra containing $p$. Then

$$
R[p]=\{h(p)\mid h\in R[t]\}.
$$

Here evaluation maps coefficients into $A$ by the structure map. Multiplication in $A$ need not commute.

## Sources

- Mathlib: [Algebra.adjoin_singleton_eq_range_aeval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Adjoin/Polynomial/Basic.lean#L53 "Algebra.adjoin_singleton_eq_range_aeval").
