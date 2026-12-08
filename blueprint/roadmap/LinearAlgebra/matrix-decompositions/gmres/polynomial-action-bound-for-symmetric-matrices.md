# Polynomial action bound for symmetric matrices

Let $A$ be a real symmetric $n\times n$ matrix, with $n\ge1$ and eigenvalues $\lambda_1,\ldots,\lambda_n$ counted with multiplicity. For every real polynomial $p$ and every $v\in\mathbb R^n$,

$$\|p(A)v\|_2\le \left(\max_{1\le i\le n}|p(\lambda_i)|\right)\|v\|_2,$$

where $p(A)$ is obtained by substituting $A$ for the variable, with constant term a multiple of the identity matrix, and $\|\cdot\|_2$ is the Euclidean norm.

## Depends on

None.

## Proof depends on

- [Spectral theorem for normal matrices](../../eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)

## Expansion

Diagonalize $A$ in an orthonormal eigenbasis. Matrix polynomial evaluation respects this conjugation and evaluates entrywise on the diagonal. Bound each squared coordinate of $p(A)v$ by $\max_i |p(\lambda_i)|^2$ times the corresponding squared coordinate of $v$, then sum. The normal-matrix diagonalization may be used over $\mathbb C$ via the inclusion of the real matrix and vector, which preserves the Euclidean norm.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.4, Proposition 6.32, proof on pp. 216–217: $p(A)=Xp(\Lambda)X^{-1}$ and $\|p(\Lambda)\|_2=\max_i|p(\lambda_i)|$, with $X$ orthogonal in the real symmetric case.
