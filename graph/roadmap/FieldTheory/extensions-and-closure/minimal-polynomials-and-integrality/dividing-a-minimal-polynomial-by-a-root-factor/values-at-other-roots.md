# Other roots in a domain are roots of the quotient

Let $R$ be a commutative ring with identity and let $S$ be a commutative $R$-algebra which is an integral domain. For $x\in S$ write $\bar m_x\in S[T]$ for the image of its minimal polynomial over $R$ (zero for a nonintegral element), and $Q_x$ for the quotient by $T-x$. For any $y\in S$ with $y\ne x$ and $\bar m_x(y)=0$, one has $Q_x(y)=0$. The distinctness condition is on the two elements of $S$.

## Sources

- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of 28 September 2025 (SHA-256 `afc82d34f4e1cfc51a6701f4e724b0726ef0fb922cb227be5217fa22950be17c`), proof of Theorem 3.7, p. 7, for evaluation of the linear-factor quotients at distinct conjugates in a splitting field. The pinned assertion requires a domain for the target algebra, not a number field or separability.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [minpolyDiv_eval_eq_zero_of_ne_of_aeval_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/MinpolyDiv.lean#L54 "minpolyDiv_eval_eq_zero_of_ne_of_aeval_eq_zero").
