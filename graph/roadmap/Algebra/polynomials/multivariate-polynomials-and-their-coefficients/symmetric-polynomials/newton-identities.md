# Newton’s identities for elementary polynomials and power sums

In a polynomial ring on a finite variable set over a commutative ring $R$ with identity,
write $e_j$ for the elementary symmetric polynomials ($e_0=1$) and $p_i$ for the power
sums. For every nonnegative integer $k$,

$$
k e_k=\sum_{i=1}^k(-1)^{i-1}e_{k-i}\,p_i.
$$

Here $k$ acts through its image in $R$. Both sides are zero when $k=0$; the equality does
not require division by $k$.

## Sources

- Milan Mossé, [*Newton’s Identities*](https://mmosse19.github.io/newton-identities.pdf), PDF of September 23, 2024, Theorem 1.1, p. 1 (positive indices and a field, using signed coefficients).
- Pinned formal statement: [MvPolynomial.mul_esymm_eq_sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Symmetric/NewtonIdentities.lean#L221 "MvPolynomial.mul_esymm_eq_sum").
