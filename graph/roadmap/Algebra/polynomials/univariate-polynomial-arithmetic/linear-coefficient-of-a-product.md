# The linear coefficient of a product of polynomials

Let $A$ be a semiring with identity, not necessarily commutative. For $p,q\in A[X]$ write $p_i,q_i$ for their coefficients of $X^i$, taking missing coefficients to be zero. The coefficient of $X$ in $pq$ is

$$
p_0q_1+p_1q_0.
$$

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.mul_coeff_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Coeff.lean#L107-L110).
