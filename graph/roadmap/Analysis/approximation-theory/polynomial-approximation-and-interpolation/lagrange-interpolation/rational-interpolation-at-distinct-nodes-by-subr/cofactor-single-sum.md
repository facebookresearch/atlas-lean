# Sylvester’s single sum for the interpolation cofactor

Let $K$ be a field and $X\subseteq K$ a set of $\ell+1$ distinct nodes, where $\ell$ is a nonnegative integer. Prescribe any values $y_x\in K$ at $x\in X$, allowing all of them to be zero. Write $f(t)=\prod_{x\in X}(t-x)$ and let $g\in K[t]$ be the unique polynomial of degree at most $\ell$ with $g(x)=y_x$ at every node. Set $\deg 0=-\infty$ and take empty products to be $1$.

For an integer $0\le j\le\ell$, put $m=\ell-j$. Define the cofactor $G_j(t)$ of $g$ by a determinant over $K[t]$. Each row starts with the coefficients of a polynomial $h$ at the $2m$ powers $\ell+m,\ldots,j+1$ in that order, using zero for missing coefficients. The row order and final column are as follows:

- For $k=m-1,\ldots,0$, take $h=t^k f$ and final entry $0$.
- For $k=m,\ldots,0$, take $h=t^k g$ and final entry $t^k$.

When $m=0$ the first block and the coefficient columns are empty and the matrix is $[1]$.

Define the denominator sum

$$
B_j(t)=\sum_{\substack{V\subseteq X\\ |V|=\ell-j}}
\frac{\displaystyle\prod_{v\in V}\bigl((v-t)y_v\bigr)}
     {\displaystyle\prod_{v\in V}\prod_{u\in X\setminus V}(v-u)}.
$$

The scalar denominators are nonzero. For the order $j$ selected in the [node test](subset-sum-node-test.md), D’Andrea, Krick and Szanto state that $G_j=B_j$ in $K[t]$ (not read; unverified). The equality holds for every $0\le j\le\ell$, including $\deg g<j$ and the case of all-zero data.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Lagrange interpolation over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Degree gives Euclidean division over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)
- [The factor theorem for a linear polynomial](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [First barycentric formula](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/first-barycentric-formula.md), for the Lagrange basis sum.
- [Rows of successive powers](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md), for the Vandermonde matrix.

## Expansion

Define the cofactor with its specified last column and the sum with factors $v-t$. The target is equality for every order, not just for the order used in interpolation.

## Sources

- C. D’Andrea, T. Krick and A. Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*](https://arxiv.org/pdf/1211.6895v3), arXiv:1211.6895v3 (22 March 2014), proof of Theorem 3.1, pp. 5–6 (not read; unverified), for the cofactor identity. They attribute the formula to Sylvester (1853), Art. 29 (not read; unverified), and to Krick and Szanto (2012), the remark after Lemma 6 (not read; unverified), as credited there.
- The cofactor convention is that of [reconstruction from a subresultant](subresultant-reconstruction.md). The extension to arbitrary orders and data, including $j=\ell$ and $g=0$, is derived here.
