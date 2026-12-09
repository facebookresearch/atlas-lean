# Back-substitution for binary invertible matrices

This page answers a question about linear systems over $\mathbb Z_q$ whose coefficient matrix is binary invertible. It asks how to solve such a system when the unknown vector must have all of its entries in $\{0,1\}$.

Let $\ell$ and $q\le2^\ell$ be positive integers, and let $\mathbb Z_q$ denote the integers modulo $q$. Let $d,k\ge0$ be integers. Let $G=[(I_d\otimes\gamma^{\top}+U)\mid V]\in\mathbb Z_q^{d\times(d\ell+k)}$ be a binary invertible matrix as defined in [Binary invertible matrix](binary-invertible-matrix.md). Here:

- $\gamma=(1,2,\dots,2^{\ell-1})$ is the gadget vector.
- $U\in\mathbb Z_q^{d\times d\ell}$ is supported strictly above a diagonal band.
- $V\in\mathbb Z_q^{d\times k}$ is arbitrary.

Throughout, $b$ ranges over $\mathbb Z_q^d$. A binary $r$ is a vector $r\in\{0,1\}^{d\ell+k}$, and $Gr\equiv b$ means $Gr=b\pmod q$.

**Proposition.** Let $G$ be a binary invertible matrix. Then for every $b$ a binary $r$ with $Gr\equiv b$ is computable by back-substitution.

## Depends on

- [Binary invertible matrix](binary-invertible-matrix.md)

## Proof depends on

None.

## Sources

- Katerina Sotiraki, Manolis Zampetakis and Giorgos Zirdelis, "PPP-Completeness with Connections to Cryptography", FOCS (2018), arXiv:1808.06407. The source states this in the proposition that follows its definition of binary invertible matrices, in the section on cSIS.
