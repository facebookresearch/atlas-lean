# The root-factor quotient of an integral element is monic

Let $S$ be a commutative algebra over a commutative ring $R$ with identity, and let $x\in S$ be integral over $R$. Let $m_x\in R[T]$ be its chosen minimal polynomial and let $Q_x\in S[T]$ be the quotient of its coefficientwise image by $T-x$. The leading coefficient of $Q_x$ is $1_S$. No domain or nontriviality hypothesis is imposed on $S$; in a zero ring the leading coefficient of the zero polynomial is also the multiplicative identity.

## Sources

- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of 28 September 2025 (SHA-256 `afc82d34f4e1cfc51a6701f4e724b0726ef0fb922cb227be5217fa22950be17c`), Theorem 3.7 and its proof, pp. 6–7, where the quotient of the monic field minimal polynomial by its root factor has top coefficient one. The pinned monicity result extends to integral elements in commutative algebras.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [minpolyDiv_monic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/MinpolyDiv.lean#L111 "minpolyDiv_monic").
