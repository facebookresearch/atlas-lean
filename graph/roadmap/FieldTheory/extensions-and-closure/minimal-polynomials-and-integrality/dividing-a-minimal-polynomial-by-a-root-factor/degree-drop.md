# Removing the root factor lowers the degree by one

Let $S$ be a commutative algebra over a commutative ring $R$ with identity, and let $x\in S$ be integral over $R$. Let $m_x\in R[T]$ be its chosen minimal polynomial and let $Q_x\in S[T]$ be the quotient of its coefficientwise image by $T-x$. Assume $0\ne1$ in $S$. Then

$$\operatorname{natdeg}(Q_x)+1=\operatorname{natdeg}(m_x).$$

Here natural degree is the usual degree on nonzero polynomials and takes value zero at the zero polynomial. The comparison is between the quotient over $S$ and the original minimal polynomial over $R$.

## Sources

- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of 28 September 2025 (SHA-256 `afc82d34f4e1cfc51a6701f4e724b0726ef0fb922cb227be5217fa22950be17c`), Theorem 3.7, pp. 6–7, for the quotient of a degree-$n$ minimal polynomial in a simple number field. The pinned successor equality only assumes an integral element and a nonzero commutative target algebra.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [natDegree_minpolyDiv_succ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/MinpolyDiv.lean#L118 "natDegree_minpolyDiv_succ").
