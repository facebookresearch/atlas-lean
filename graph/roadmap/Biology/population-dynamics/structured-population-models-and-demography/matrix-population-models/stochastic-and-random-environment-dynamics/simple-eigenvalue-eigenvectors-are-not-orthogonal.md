# Left and right eigenvectors of a simple eigenvalue are not orthogonal

Let $n\ge1$, let $A=(a_{ij})$ be a complex $n\times n$ matrix and let $\lambda$ be a [simple eigenvalue](../is-simple-eigenvalue.md) of $A$, a root of multiplicity one of the characteristic polynomial $p_A(z)=\det(zI-A)$. Let $w\ne0$ be a right eigenvector, $Aw=\lambda w$, and $v\ne0$ a left eigenvector, $v^{\mathsf T}A=\lambda v^{\mathsf T}$, and write $v^{\mathsf T}w=\sum_iv_iw_i$ for the bilinear pairing, without complex conjugation.

Then $v^{\mathsf T}w\ne0$. Moreover the adjugate of $\lambda I-A$ is $c\,wv^{\mathsf T}$ for a nonzero $c\in\mathbb C$, and $p_A'(\lambda)=c\,v^{\mathsf T}w$.

The statement concerns the bilinear pairing; for a non-real eigenvalue of a real matrix, or for complex matrices, the Hermitian product $\sum_i\overline{v_i}w_i$ may vanish.

## Depends on

- [Is Simple Eigenvalue](../is-simple-eigenvalue.md)

## Proof depends on

- [Jacobi's formula](../../../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/jacobi-s-formula/jacobi-det-derivative.md), in the form $\frac{d}{dz}\det(zI-A)=\operatorname{tr}\operatorname{adj}(zI-A)$.

## Expansion

A good expansion shows first that the eigenspace of a simple eigenvalue has dimension one, so that $\lambda I-A$ has rank $n-1$ and a nonzero adjugate of rank one.

## Sources

- ATLAS, [Is Simple Eigenvalue](../is-simple-eigenvalue.md), for the definition only. The statement is derived here.
