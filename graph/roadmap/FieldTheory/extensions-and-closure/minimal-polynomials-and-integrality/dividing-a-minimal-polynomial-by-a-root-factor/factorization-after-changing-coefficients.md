# The chosen factor and its quotient recover the minimal polynomial

Let $S$ be a commutative algebra over a commutative ring $R$ with identity and let $x\in S$. Write $m_x\in R[T]$ for its minimal polynomial (zero for a nonintegral element), $\bar m_x$ for its coefficientwise image in $S[T]$, and $Q_x$ for the quotient of $\bar m_x$ by $T-x$. Then the following identity holds in $S[T]$:

$$Q_x(T)(T-x)=\bar m_x(T).$$

In particular the coefficient map has already been applied on the right. No injection of $R$ into $S$ is assumed.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (1.8), p. 4, for linear-factor division with evaluation as remainder over a commutative ring; here the polynomial being divided is the coefficientwise image of the chosen minimal polynomial.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [minpolyDiv_spec](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/MinpolyDiv.lean#L36 "minpolyDiv_spec").
