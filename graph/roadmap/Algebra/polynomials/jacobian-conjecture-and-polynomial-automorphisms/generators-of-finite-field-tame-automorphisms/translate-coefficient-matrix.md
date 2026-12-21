# Invertibility of the translate coefficient matrix

Let $p$ be prime, $k\ge 0$ an integer and $N=kp+p-1$. In the field $\mathbb F_p$ of integers modulo $p$, form the square matrix $A$ with entries

$$
A_{ij}=\binom{N}{j}i^j\qquad(0\le i,j<p).
$$

The row index $i$ is reduced modulo $p$ in this formula, as is the integer binomial coefficient. The convention is $0^0=1$. Then $A$ is invertible over $\mathbb F_p$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Every field has a smallest subfield, a copy of the rationals or of a prime field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/smallest-subfield-of-a-field.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md), for the inverse of a square matrix over a field.

## Proof depends on

- A square matrix over a field is invertible exactly when its determinant is nonzero.
- A Vandermonde matrix with rows $(1,t,\ldots,t^{p-1})$ at $p$ distinct field elements $t$ has nonzero determinant.
- For $0\le j<p$, the binomial coefficient $\binom{kp+p-1}{j}$ is nonzero modulo $p$.
- Multiplying on the right by a diagonal matrix scales columns. A diagonal matrix over a field with all diagonal entries nonzero is invertible.

## Sources

- Stefan Maubach and Roel Willems, [*Polynomial automorphisms over finite fields: Mimicking tame maps by the Derksen group*](https://www.math.bas.bg/serdica/2011/2011-305-322.pdf), *Serdica Mathematical Journal* 37 (2011), no. 4, 305–322, proof of Lemma 2.4, p. 309, for the coefficient matrix and its invertibility.
- Mathlib, [`Choose.choose_modEq_choose_mod_mul_choose_div_nat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Lucas.lean#L69-L72 "Choose.choose_modEq_choose_mod_mul_choose_div_nat") and [`Nat.Prime.coprime_choose_of_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Dvd.lean#L41-L45 "Nat.Prime.coprime_choose_of_lt") for reduction modulo $p$ and coprimality in the smaller binomial row; [`Matrix.det_vandermonde_ne_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L234-L237 "Matrix.det_vandermonde_ne_zero_iff") for the Vandermonde determinant.
- Mathlib, [`Matrix.mul_diagonal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L384-L387 "Matrix.mul_diagonal"), [`Matrix.isUnit_diagonal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L574-L576 "Matrix.isUnit_diagonal") and [`Matrix.isUnit_iff_isUnit_det`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L125-L126 "Matrix.isUnit_iff_isUnit_det") for the column scaling and the invertibility criteria.
