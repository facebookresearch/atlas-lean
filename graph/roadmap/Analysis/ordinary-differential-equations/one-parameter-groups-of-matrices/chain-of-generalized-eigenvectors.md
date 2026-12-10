# Chain of generalized eigenvectors at one eigenvalue

Let $A$ be a square matrix, let $\lambda$ be an eigenvalue, and write $N=A-\lambda I$, where $I$ is the identity matrix. For an integer $k\geq1$, choose a vector $w$ for which

$$
N^k w=0,\qquad N^{k-1}w\ne 0.
$$

The **chain of generalized eigenvectors** ending at $w$ is the ordered list $v_1,\ldots,v_k$ defined backwards by $v_k=w$ and $v_j=Nv_{j+1}$ for $j=k-1,\ldots,1$. For $k=1$ the list consists of $w$ alone.

## Depends on

- [Complex Square Matrix](../../not-yet-classified/crouzeix-constant/complex-square-matrix.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md): the first vector of the chain.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.7.2, p. 166, shifted-power conditions and chain relations immediately after Example 3.7.2.
