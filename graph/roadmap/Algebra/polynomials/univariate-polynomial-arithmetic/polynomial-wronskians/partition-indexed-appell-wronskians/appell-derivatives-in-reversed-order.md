# Reversing the derivative matrix of an Appell family

Let $A_m\in\mathbb R[x]$ for $m\ge0$ satisfy $A_0=1$ and $A_m'=m A_{m-1}$ for $m\ge1$. Set $B_m=A_m/m!$ for $m\ge0$ and $B_m=0$ for negative integers $m$. Given a partition with $r$ positive parts $\lambda_1\ge\cdots\ge\lambda_r$, set $n_i=\lambda_{r+1-i}+i-1$ and $W_{ij}=A_{n_i}^{(j-1)}$ for $1\le i,j\le r$.

After division of each row $i$ by $n_i!$ and reversal of both index orders, the entries are

$$
\frac{W_{r+1-i,r+1-j}}{n_{r+1-i}!}=B_{\lambda_i-i+j}.
$$

Thus $\det W=(\prod_i n_i!)\det[B_{\lambda_i-i+j}]_{i,j=1}^r$. This determinant identity includes the empty partition, with both determinants and the empty product equal to one.

## Depends on

- [Young's lattice](../../../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md): the diagram of a partition.
- [Appell sequence](../../../../../NumberTheory/special-numbers/bernoulli-numbers/is-appell-sequence.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- Formal differentiation annihilates constant polynomials.

## Expansion

Check the source for row and column order. Treat derivatives past the polynomial degree by the negative-index convention before reversing both indices.

## Sources

- Niels Bonneux, Zachary Hamaker, John Stembridge and Marco Stevens, *Wronskian Appell polynomials and symmetric functions*, DOI 10.1016/j.aam.2019.101932.
