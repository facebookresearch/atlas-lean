# Chain of generalized eigenvectors at one eigenvalue

Work over $K=\mathbb R$ or $K=\mathbb C$. Let $A$ be an $n\times n$ matrix over $K$, let $\lambda\in K$ be an eigenvalue, and put $N=A-\lambda I_n$, where $I_n$ has ones on the diagonal and zeros elsewhere. For an integer $k\geq1$, choose $w\in K^n$ for which

$$
N^k w=0,\qquad N^{k-1}w\ne 0.
$$

The **chain of generalized eigenvectors** ending at $w$ is the ordered list $v_1,\ldots,v_k$ defined backwards by $v_k=w$ and $v_j=Nv_{j+1}$ for $j=k-1,\ldots,1$. For $k=1$ the list consists of $w$ alone.

## Depends on

- [Complex Square Matrix](../../operator-theory/spectral-theory/crouzeix-constant/complex-square-matrix.md)
- [Matrix Operator](../linear-systems-and-fundamental-matrices/matrix-operator.md): matrix–vector multiplication; the linked page gives the real case, and here the action is over $K$.
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md): the first vector of the chain.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.7.2, p. 166, shifted-power conditions and chain relations immediately after Example 3.7.2. The worked example is real; the same chain relations apply over the complex field.

## Related topics

- [Matrix of an endomorphism on a Jordan chain](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/to-matrix-eq-jordan-block.md): the case in which the chain is a basis.
