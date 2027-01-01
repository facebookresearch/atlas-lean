# Derivative of a simple eigenvalue

Let $n\ge1$, let $A=(a_{ij})$ be a complex $n\times n$ matrix and let $\lambda$ be a [simple eigenvalue](../is-simple-eigenvalue.md) of $A$, a root of multiplicity one of the characteristic polynomial $p_A(z)=\det(zI-A)$. Let $w\ne0$ be a right eigenvector, $Aw=\lambda w$, and $v\ne0$ a left eigenvector, $v^{\mathsf T}A=\lambda v^{\mathsf T}$, and write $v^{\mathsf T}w=\sum_iv_iw_i$ for the bilinear pairing, without complex conjugation. Let $\Lambda$ be the function near $A$ given by [the smooth dependence of a simple eigenvalue on the entries](simple-eigenvalue-depends-smoothly-on-the-entries.md), with $\Lambda(A)=\lambda$. Then for all $i,j$

$$
\frac{\partial\Lambda}{\partial a_{ij}}(A)=\frac{v_iw_j}{v^{\mathsf T}w},
$$

as a complex derivative in the entry $a_{ij}$; the denominator is nonzero by [the non-orthogonality of the eigenvectors](simple-eigenvalue-eigenvectors-are-not-orthogonal.md). This holds for every simple eigenvalue, real or not, of a real or complex matrix; for a simple real eigenvalue of a real matrix it is [Caswell's sensitivity formula](../eigenvalue-sensitivity.md).

## Depends on

- [Is Simple Eigenvalue](../is-simple-eigenvalue.md)
- [A simple eigenvalue depends smoothly on the matrix entries](simple-eigenvalue-depends-smoothly-on-the-entries.md)

## Proof depends on

- [Left and right eigenvectors of a simple eigenvalue are not orthogonal](simple-eigenvalue-eigenvectors-are-not-orthogonal.md)

## Expansion

A good expansion differentiates the identity $\det(\Lambda(B)I-B)=0$ in the entry $b_{ij}$ and computes the two partial derivatives of the characteristic polynomial through the adjugate.

## Sources

- ATLAS, [Caswell's sensitivity formula](../eigenvalue-sensitivity.md), for the real case. The form given here for an arbitrary simple eigenvalue and its proof are derived here.
- J. R. Magnus, "On differentiating eigenvalues and eigenvectors", *Econometric Theory* 1 (1985), 179–191, Theorem 2, eq. (17) (not read; unverified), for the differentiability of a simple eigenvalue and its derivative.
