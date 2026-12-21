# Coefficients after scaling the polynomial variable

Let $R$ be a unital semiring, $p\in R[X]$, $r\in R$ and $k$ a nonnegative integer.
Write $[X^k]q$ for the coefficient of $X^k$ in a polynomial $q$, taken to be zero
outside its support. Substituting $rX$ for $X$ gives

$$
[X^k]\bigl(p(rX)\bigr)=([X^k]p)\,r^k.
$$

The factor $r^k$ occurs on the right; multiplication in $R$ need not commute.
The formula includes $r=0$, with $r^0=1$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.comp_C_mul_X_coeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Degree.lean#L106 "Polynomial.comp_C_mul_X_coeff").
