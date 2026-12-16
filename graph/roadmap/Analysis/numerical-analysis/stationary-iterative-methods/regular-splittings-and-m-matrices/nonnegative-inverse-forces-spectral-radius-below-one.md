# A nonnegative inverse of I − B forces ρ(B) < 1

Let $B$ be a real $n \times n$ matrix with nonnegative entries, with the convention that the spectral radius of the empty matrix ($n = 0$) is $0$. Then $\rho(B) < 1$ if and only if $I - B$ is nonsingular and $(I - B)^{-1}$ has nonnegative entries.

## Proof sketch

For $n = 0$, both conditions hold. For $n \ge 1$, if $\rho(B) < 1$, the Neumann series $\sum_{k \ge 0} B^k$ converges to $(I - B)^{-1}$ and each summand is entrywise nonnegative.

## Remarks

The source's claims beyond the statement above. Saad proves the converse using a nonzero nonnegative eigenvector $u$ with $Bu = \rho(B)u$. Invertibility gives $(I - B)^{-1}u = u/(1 - \rho(B))$. The inverse and $u$ are entrywise nonnegative, so any positive component of $u$ forces $1 - \rho(B) > 0$ (Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10, proof of Theorem 1.29, p. 30).

## Proof depends on

- [Neumann series](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/inv-one-sub-nonneg.md)
- [I − B is invertible when ρ(B) < 1](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-unit-one-sub-of-spectral-radius-lt-on.md)

## Informally uses

- [Perron eigenvector of a nonnegative matrix](perron-eigenvector-of-a-nonnegative-matrix.md): the source's proof of the converse uses a nonnegative eigenvector for $\rho(B)$.

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003, Section 1.10, Theorem 1.29 and its proof. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
