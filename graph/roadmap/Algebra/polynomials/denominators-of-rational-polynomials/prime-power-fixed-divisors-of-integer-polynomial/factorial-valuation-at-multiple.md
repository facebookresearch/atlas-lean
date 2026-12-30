# The p-adic valuation of a factorial at a multiple of p

Let $p$ be a prime. For a positive integer $m$, write $v_p(m)$ for the largest nonnegative integer $j$ such that $p^j$ divides $m$. For every integer $k\geq 0$,

$$
v_p((pk)!)=v_p(k!)+k.
$$

Here $0!=1$.

## Sources

- Mathlib: [`multiplicity_factorial_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean#L635 "multiplicity_factorial_mul").
