# Shifting a coefficient by multiplication by a variable

Let $R$ be a commutative semiring with identity, $\sigma$ any set, $P\in R[X_u:u\in\sigma]$ and $s\in\sigma$. For every finitely supported exponent vector $m:\sigma\to\mathbb N$, let $e_s$ be $1$ at $s$ and $0$ elsewhere. Then

$$
[X^{m+e_s}](P X_s)=[X^m]P,
$$

where brackets extract the indicated coefficient.

## Sources

- Mathlib, [`MvPolynomial.coeff_mul_X`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L662-L663), `Mathlib.Algebra.MvPolynomial.Basic`, revision `fc4f59e577fe`.
