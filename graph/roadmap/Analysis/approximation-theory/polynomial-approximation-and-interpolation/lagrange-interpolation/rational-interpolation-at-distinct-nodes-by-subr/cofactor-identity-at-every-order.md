# Sylvester’s single sum for the interpolation cofactor at every order

Let $K$ be a field, $\ell\ge 0$ an integer and $X\subseteq K$ a set of $\ell+1$ distinct nodes. Prescribe arbitrary values $y_x\in K$ for $x\in X$, including the possibility that all are zero. Fix an integer $0\le j\le\ell$ and put $m=\ell-j$.

Let $g\in K[t]$ be the interpolating polynomial of degree at most $\ell$, with $\deg 0=-\infty$. Write $G_j$ for the cofactor determinant of $g$ with degree slots $\ell+1,\ell$ and $B_j$ for the denominator sum with factors $(v-t)y_v$. Then

$$
G_j(t)=B_j(t)\quad\text{in }K[t].
$$

This holds even for $\deg g < j$. At $j=\ell$ both sides are $1$ by the one-entry determinant and the empty product convention. For all-zero data and $j < \ell$ both are zero.

## Depends on

- [The interpolation cofactor determinant](interpolation-cofactor-determinant.md)
- [The denominator sum over node subsets](interpolation-denominator-sum.md)

## Proof depends on

- [Lagrange columns for the interpolation cofactor](lagrange-columns-for-the-interpolation-cofactor.md)
- [The cofactor for data supported on one subset](cofactor-for-data-supported-on-one-subset.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Sum over a union of pairwise disjoint finite sets](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md)

## Expansion

Check that expanding the coefficient columns and grouping the surviving terms by their set of nodes counts each subset contribution exactly once. Verify both endpoints and all-zero data over every field, including finite fields.

## Sources

For the order $j$ selected in the [node test](subset-sum-node-test.md), D’Andrea, Krick and Szanto state that $G_j=B_j$ in $K[t]$ (not read; unverified). The source credit below concerns that order only.

- C. D’Andrea, T. Krick and A. Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*](https://arxiv.org/pdf/1211.6895v3), arXiv:1211.6895v3 (22 March 2014), proof of Theorem 3.1, pp. 5–6 (not read; unverified), for the cofactor identity. They attribute the formula to Sylvester (1853), Art. 29 (not read; unverified), and to Krick and Szanto (2012), the remark after Lemma 6 (not read; unverified), as credited there.
- The cofactor convention is that of [reconstruction from a subresultant](subresultant-reconstruction.md). The extension to arbitrary orders and data, including $j=\ell$ and $g=0$, is derived here.
