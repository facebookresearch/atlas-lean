# Elasticities of a nonzero simple eigenvalue sum to one

Let $n\ge1$, let $A=(a_{ij})$ be a complex $n\times n$ matrix and let $\lambda$ be a [simple eigenvalue](../is-simple-eigenvalue.md) of $A$, a root of multiplicity one of the characteristic polynomial $p_A(z)=\det(zI-A)$. Let $w\ne0$ be a right eigenvector, $Aw=\lambda w$, and $v\ne0$ a left eigenvector, $v^{\mathsf T}A=\lambda v^{\mathsf T}$, and write $v^{\mathsf T}w=\sum_iv_iw_i$ for the bilinear pairing, without complex conjugation. Assume $\lambda\ne0$, and let $e_{ij}=\frac{a_{ij}}{\lambda}\cdot\frac{v_iw_j}{v^{\mathsf T}w}$ be the elasticities, the [derivative of the eigenvalue](derivative-of-a-simple-eigenvalue.md) in $a_{ij}$ multiplied by $a_{ij}/\lambda$. Then

$$
\sum_{i,j}e_{ij}=1 .
$$

The eigenvalue need not be dominant, real or positive, and the matrix need not be nonnegative; for the dominant eigenvalue of a primitive nonnegative matrix this is [the sum of the elasticities](../sum-elasticities.md) on the parent page.

## Depends on

- [Is Simple Eigenvalue](../is-simple-eigenvalue.md)
- [Derivative of a simple eigenvalue](derivative-of-a-simple-eigenvalue.md)

## Proof depends on

- [Left and right eigenvectors of a simple eigenvalue are not orthogonal](simple-eigenvalue-eigenvectors-are-not-orthogonal.md)

## Expansion

A good expansion writes the sum as $v^{\mathsf T}Aw/(\lambda\,v^{\mathsf T}w)$.

## Sources

- ATLAS, [Elasticities sum to one](../sum-elasticities.md), for the primitive case. The identity for a nonzero simple eigenvalue is derived here.
- H. Caswell, *Sensitivity Analysis: Matrix Methods in Demography and Ecology*, Demographic Research Monographs, Springer, 2019, <https://doi.org/10.1007/978-3-030-10534-1>, Sec. 3.4, eqs. (3.42)–(3.46), for the dominant eigenvalue (not read; unverified).
