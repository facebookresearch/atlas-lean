# Contracting a product with a polynomial in a power of the variable

Let $R$ be a commutative semiring with identity, $x$ an indeterminate and $d$ a positive integer. For $F\in R[x]$, define its contraction $C_d(F)\in R[x]$ by

$$
C_d(F)=\sum_{j\ge 0} ([x^{dj}]F)\,x^j,
$$

where $j$ ranges over the nonnegative integers and $[x^{dj}]F$ denotes the coefficient of $x^{dj}$ in $F$. For all $P,Q\in R[x]$,

$$
C_d\bigl(P(x)Q(x^d)\bigr)=C_d(P)\,Q(x).
$$

## Sources

- Mathlib, [`Polynomial.coeff_contract`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Expand.lean#L186-L195 "Polynomial.coeff_contract") for the coefficients of the contraction and [`Polynomial.contract_mul_expand`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Expand.lean#L214-L229 "Polynomial.contract_mul_expand") for the identity.
