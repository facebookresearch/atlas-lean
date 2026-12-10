# Binary invertible matrix

This page defines binary invertible matrices. These are structured matrices over $\mathbb Z_q$, built from the gadget vector, and the constrained SIS problem uses them as its constraint matrix.

Let $\ell$ and $q$ be positive integers, and let $\mathbb Z_q$ denote the integers modulo $q$. Let $d,k\ge0$ be integers.

- The gadget vector is $\gamma=(1,2,\dots,2^{\ell-1})\in\mathbb Z_q^{\ell}$.
- $I_d$ is the $d\times d$ identity matrix, and $\otimes$ is the Kronecker product. Thus $I_d\otimes\gamma^{\top}$ is the $d\times d\ell$ block-diagonal matrix whose $i$-th row carries $\gamma^{\top}$ in columns $(i-1)\ell+1,\dots,i\ell$.
- $U\in\mathbb Z_q^{d\times d\ell}$ is supported strictly above a diagonal band. Following the source, its non-zero entries lie only above the $(\ell+1)$-diagonal, so row $i$ of $U$ is zero in its first $i\ell$ columns.
- $V\in\mathbb Z_q^{d\times k}$ is arbitrary.
- $[X\mid Y]$ denotes the column-wise concatenation of $X$ and $Y$.

**Definition.** Fix $q\le2^\ell$ and the gadget vector $\gamma=(1,2,\dots,2^{\ell-1})$. Then a matrix $G=[(I_d\otimes\gamma^{\top}+U)\mid V]\in\mathbb Z_q^{d\times(d\ell+k)}$ with $U$ supported strictly above a diagonal band and $V$ arbitrary is called **binary invertible**.

## Depends on

None.

## Proof depends on

None.

## Sources

- Katerina Sotiraki, Manolis Zampetakis and Giorgos Zirdelis, "PPP-Completeness with Connections to Cryptography", FOCS (2018), arXiv:1808.06407. The source gives this as Definition "Binary Invertible Matrix" in its section on cSIS.
