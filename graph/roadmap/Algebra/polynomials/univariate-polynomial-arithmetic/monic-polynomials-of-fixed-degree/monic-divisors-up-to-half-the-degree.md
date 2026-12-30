# Testing irreducibility by monic divisors up to half the degree

Let $R$ be a commutative semiring without zero divisors. Let $p\in R[X]$
be monic and different from $1$, and let $d$ be its degree. Then $p$ is
irreducible if and only if no monic polynomial $q\in R[X]$ with

$$
1\le \deg q\le \left\lfloor\frac{d}{2}\right\rfloor
$$

divides $p$ in $R[X]$.

## Sources

- Mathlib, [`Polynomial.Monic.irreducible_iff_lt_natDegree_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Monic.lean#L359-L362), with the [commutative semiring assumption](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Monic.lean#L281) and the [assumption on zero divisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Monic.lean#L321).
