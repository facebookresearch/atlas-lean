# A downward recurrence for the coefficients of the quotient

Let $S$ be a commutative algebra over a commutative ring $R$ with identity and let $x\in S$. Write $m_x\in R[T]$ for its minimal polynomial (zero for a nonintegral element), $\bar m_x$ for its coefficientwise image in $S[T]$, and $Q_x$ for the quotient of $\bar m_x$ by $T-x$. Denote the coefficient of $T^i$ in $Q_x$ by $b_i$, and that in $\bar m_x$ by $a_i$, using zero outside the support. For every $i\in\mathbb N$,

$$b_i=a_{i+1}+b_{i+1}x.$$

Thus the coefficient from the minimal polynomial is the one at index $i+1$, not at $i$.

## Sources

- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of 28 September 2025 (SHA-256 `afc82d34f4e1cfc51a6701f4e724b0726ef0fb922cb227be5217fa22950be17c`), proof of Theorem 3.7, p. 7, for the quotient coefficients expressed as sums of powers of an algebraic integer. The recurrence at every index over arbitrary commutative algebras is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [coeff_minpolyDiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/MinpolyDiv.lean#L41 "coeff_minpolyDiv").
