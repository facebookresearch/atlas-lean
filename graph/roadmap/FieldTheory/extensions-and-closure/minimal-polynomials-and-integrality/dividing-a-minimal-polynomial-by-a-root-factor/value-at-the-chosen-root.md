# Value of the quotient at the chosen root

Let $S$ be a commutative algebra over a commutative ring $R$ with identity and let $x\in S$. Write $m_x\in R[T]$ for its minimal polynomial (zero for a nonintegral element), $\bar m_x$ for its coefficientwise image in $S[T]$, and $Q_x$ for the quotient of $\bar m_x$ by $T-x$. Evaluating at $x$ gives

$$Q_x(x)=\bar m_x'(x),$$

where the prime denotes the formal derivative. There is no hypothesis that this derivative value is nonzero.

## Sources

- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of 28 September 2025 (SHA-256 `afc82d34f4e1cfc51a6701f4e724b0726ef0fb922cb227be5217fa22950be17c`), proof of Theorem 3.7, p. 7, for the interpolation calculation at the conjugates in characteristic zero. The pinned evaluation identity does not assume separability, and involves no division by the derivative.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [eval_minpolyDiv_self](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/MinpolyDiv.lean#L51 "eval_minpolyDiv_self").
