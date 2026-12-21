# The quotient by the chosen linear root factor

Let $R$ be a commutative ring with identity, let $S$ be a commutative $R$-algebra, and fix $x\in S$. Write $m_x\in R[T]$ for the minimal polynomial used here: a chosen monic polynomial of least degree annihilating $x$ if $x$ is integral, and the zero polynomial otherwise. Write $\bar m_x\in S[T]$ for the polynomial obtained by applying the structure map to its coefficients.

Define $Q_x\in S[T]$ to be the **quotient** in division of $\bar m_x$ by the monic divisor $T-x$. This operation takes place in $S[T]$; it does not form a quotient ring.

## Sources

- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of 28 September 2025 (SHA-256 `afc82d34f4e1cfc51a6701f4e724b0726ef0fb922cb227be5217fa22950be17c`), Theorem 3.7, pp. 6–7, for this quotient polynomial in a simple number field. The pinned construction allows a general commutative algebra and uses the zero-polynomial convention when $x$ is not integral.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [minpolyDiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/MinpolyDiv.lean#L34 "minpolyDiv").
