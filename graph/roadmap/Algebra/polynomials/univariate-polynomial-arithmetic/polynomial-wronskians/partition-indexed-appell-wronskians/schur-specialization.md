# Normalized Appell Wronskians as specializations of Schur functions

Let $A_0,A_1,\ldots\in\mathbb R[x]$ be an Appell sequence normalized by $A_0=1$: for $m\ge1$ its derivatives satisfy $A_m'=mA_{m-1}$. For a partition $\lambda$ with positive parts $\lambda_1\ge\cdots\ge\lambda_r$, put $N=|\lambda|=\sum_i\lambda_i$. Define an increasing degree vector and a polynomial by

$$
n_i=\lambda_{r+1-i}+i-1\quad(1\le i\le r),\qquad
A_\lambda(x)=\frac{\det\bigl[A_{n_i}^{(j-1)}(x)\bigr]_{1\le i,j\le r}}{\prod_{1\le i<j\le r}(n_j-n_i)}.
$$

The superscript in the determinant denotes the order of differentiation, with order zero leaving the polynomial unchanged. Use $A_\varnothing=1$. Let $H(\lambda)$ be the product of the hook lengths of all cells of $\lambda$, and $F_\lambda$ the number of standard Young tableaux of shape $\lambda$. The empty hook product and $F_\varnothing$ are both one.

In the ring $\Lambda=\mathbb Z[h_1,h_2,\ldots]$ of symmetric functions, $h_m$ denotes the complete homogeneous symmetric function of degree $m$. Let $\varphi_A:\Lambda\to\mathbb R[x]$ be the ring homomorphism specified by $\varphi_A(h_m)=A_m(x)/m!$ for $m\ge1$. The Schur function of $\lambda$ is the element $s_\lambda=\det[h_{\lambda_i-i+j}]_{1\le i,j\le r}$ of $\Lambda$, with $h_0=1$ and $h_m=0$ for $m<0$, and $s_\varnothing=1$ (the first Jacobi–Trudi formula, taken as the definition in (3.5), v1, p. 5). Its specialization is

$$
\varphi_A(s_\lambda)=\frac{A_\lambda(x)}{H(\lambda)}=\frac{F_\lambda}{N!}\,A_\lambda(x).
$$

## Depends on

- [Appell sequence](../../../../../NumberTheory/special-numbers/bernoulli-numbers/is-appell-sequence.md) and [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), with real coefficients and the additional normalization $A_0=1$ from Definition 3.1 (v1, p. 5).
- [Young's lattice](../../../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md), [Hook length of a cell](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/hook-length.md) and [Number of standard Young tableaux](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count.md), for the partition, its hook product and the standard-tableau count.
- Bonneux–Hamaker–Stembridge–Stevens, (1.2), (3.2), §3.2 and (4.1) (v1, pp. 1, 4–6), for the Vandermonde normalization and the homomorphism on the free generators of the symmetric-function ring.

## Proof depends on

- The proof of Theorem 4.1 (v1, p. 7) uses the Appell derivative rule to factor $n_i!$ from each Wronskian row; reversing both row and column orders gives the specialized determinant that defines $s_\lambda$.
- The degree-vector identity $H(\lambda)=\prod_i n_i!/\prod_{i<j}(n_j-n_i)$ in (3.3), and the [Hook length formula](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count-mul-prod-hook-length.md) in (3.1) (v1, p. 4), supply the two normalization factors.
- [Missing hook lengths in a row of a partition](missing-hook-lengths-in-a-row.md)
- [Reversing the derivative matrix of an Appell family](appell-derivatives-in-reversed-order.md)

## Expansion

Check the source for the two normalizations. Apply the specialization to the entries of the Jacobi–Trudi determinant, including zero and negative indices. Identify the resulting determinant by reversing both index orders. Translate the decreasing row parameters into the increasing degree vector, then use the hook length formula to obtain the tableau factor. Check the empty diagram separately.

## Sources

- Niels Bonneux, Zachary Hamaker, John Stembridge and Marco Stevens, [*Wronskian Appell polynomials and symmetric functions*](https://doi.org/10.1016/j.aam.2019.101932), *Advances in Applied Mathematics* **111** (2019), article 101932. Locators for [arXiv:1812.01864v1](https://arxiv.org/abs/1812.01864v1): (1.2), p. 1; partitions, (3.1)–(3.5) and Definition 3.1, pp. 3–5; empty partition and (4.1), p. 6; Theorem 4.1, (4.2) and proof, p. 7.
