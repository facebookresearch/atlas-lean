# Nilpotence of a polynomial can be tested on its coefficients

Let $R$ be a commutative ring with identity and write $f=\sum_\alpha c_\alpha X^\alpha$ in $R[X_1,\ldots,X_r]$. A positive power of $f$ is zero if and only if, for each exponent vector $\alpha$, some positive power of $c_\alpha$ is zero. The exponent in this coefficient test may depend on $\alpha$.

## Remarks

The [MvPolynomial.isNilpotent_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L46 "MvPolynomial.isNilpotent_iff") equivalence holds for any set indexing the variables.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (3.37), p. 15, and its solution, part (1′), p. 172.
