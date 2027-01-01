# Divisibility by a power of the indeterminate

Let $R$ be a semiring with identity, not necessarily commutative, and let $f\in R[X]$ with $X$ central. Write $a_d$ for the coefficient of $X^d$ in $f$, taking absent coefficients to be zero. For every nonnegative integer $n$,

$$
X^n\mid f\quad\Longleftrightarrow\quad a_d=0\text{ for every integer }0\leq d<n.
$$

Divisibility means $f=X^n g$ for some $g\in R[X]$. At $n=0$ the coefficient condition is empty.

## Sources

- Mathlib: [`Polynomial.X_pow_dvd_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L48 "Polynomial.X_pow_dvd_iff").
