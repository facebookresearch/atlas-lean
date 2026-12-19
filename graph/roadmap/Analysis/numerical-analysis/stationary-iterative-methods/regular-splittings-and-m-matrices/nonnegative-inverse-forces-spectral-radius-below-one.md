# A nonnegative inverse of I − B forces ρ(B) < 1

Let $\iota$ be a finite type and let $B$ be a real square matrix indexed by $\iota$ with nonnegative entries, $B_{ij} \ge 0$ for all $i, j$. Write $\rho(B)$ for the spectral radius of $B$, the supremum of $|\lambda|$ over the complex eigenvalues $\lambda$ of $B$, which is $0$ when $\iota$ is empty. Then $\rho(B) < 1$ if and only if $I - B$ is invertible and its inverse $(I - B)^{-1}$ has nonnegative entries.

## Proof sketch

When $\iota$ is empty, both conditions hold. If $\rho(B) < 1$, the Neumann series $\sum_{k \ge 0} B^k$ converges to $(I - B)^{-1}$ and each summand is entrywise nonnegative. Conversely, if $I - B$ is invertible and $(I - B)^{-1}$ is entrywise nonnegative, the partial sums $\sum_{j=0}^{k} B^j = (I - B)^{-1} - (I - B)^{-1}B^{k+1}$ are entrywise nondecreasing in $k$ and bounded above by $(I - B)^{-1}$, so the series $\sum_{k \ge 0} B^k$ converges, $B^k \to 0$, and therefore $\rho(B) < 1$.

## Remarks

The source's claims beyond the statement above. Saad proves the converse using a nonzero nonnegative eigenvector $u$ with $Bu = \rho(B)u$. Invertibility gives $(I - B)^{-1}u = u/(1 - \rho(B))$. The inverse and $u$ are entrywise nonnegative, so any positive component of $u$ forces $1 - \rho(B) > 0$ (Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10, proof of Theorem 1.29, p. 30).

## Informally uses

- [Perron eigenvector of a nonnegative matrix](perron-eigenvector-of-a-nonnegative-matrix.md): the source's proof of the converse uses a nonnegative eigenvector for $\rho(B)$.

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003, Section 1.10, Theorem 1.29 (p. 29) and its proof (pp. 29–30), stated there for real square matrices with nonnegative entries. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
