# Term count of a polynomial product

Let $R$ be a semiring and $P,Q\in R[X]$. Write $s(P)$ for the number of
nonnegative integers $i$ at which the coefficient of $X^i$ in $P$ is nonzero.
In particular $s(0)=0$. Then

$$
s(PQ)\le s(P)s(Q).
$$

## Sources

- Mathlib, [`Polynomial.card_support_mul_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Coeff.lean#L54-L56).
