# Coefficients after a power substitution

Let $R$ be a commutative semiring with identity, $x$ an indeterminate, $P\in R[x]$, $d$ a positive integer and $n$ a nonnegative integer. Write $[x^i]$ for the coefficient of $x^i$ for each nonnegative integer $i$. Then

$$
[x^n]P(x^d)=
\begin{cases}
[x^{n/d}]P(x) & \text{if }d\mid n,\\
0 & \text{otherwise}.
\end{cases}
$$

## Sources

- Mathlib, [`Polynomial.coeff_expand`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Expand.lean#L90-L107 "Polynomial.coeff_expand").
