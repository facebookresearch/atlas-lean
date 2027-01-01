# The cofactor for data supported on one subset

Let $K$ be a field, $\ell\ge 0$ an integer and $X\subseteq K$ a set of $\ell+1$ distinct nodes. Fix an integer $0\le j\le\ell$, put $m=\ell-j$ and choose $V\subseteq X$ of size $m$. For each $x\in X$ prescribe $y_x\in K$ with $y_x=0$ for $x\notin V$. The values on $V$ may also vanish.

For the interpolation cofactor determinant $G_j$ with degree slots $\ell+1,\ell$ and $\deg 0=-\infty$, one has

$$
G_j(t)=
\frac{\displaystyle\prod_{v\in V}\bigl((v-t)y_v\bigr)}
     {\displaystyle\prod_{v\in V}\prod_{u\in X\setminus V}(v-u)}
\quad\text{in }K[t].
$$

All scalar differences in the denominator are nonzero. Empty products are $1$, so the statement includes $m=0$ with $V=\varnothing$ and $G_\ell=1$.

## Depends on

- [The interpolation cofactor determinant](interpolation-cofactor-determinant.md)
- [Subsets of prescribed finite cardinality](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/subsets-of-prescribed-finite-cardinality/subsets-of-prescribed-finite-cardinality.md)

## Proof depends on

- [Lagrange columns for the interpolation cofactor](lagrange-columns-for-the-interpolation-cofactor.md)
- [The factor theorem for a linear polynomial](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [Rows of successive powers](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md), for the Vandermonde matrix.
- [Polynomial equality from agreement at distinct nodes](polynomial-equality-at-distinct-nodes.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Expansion

Verify the change from coefficients to evaluations on $V$ after removing the factors for $X\setminus V$. Check that its determinant cancels with the correct sign, including in positive characteristic, without cancelling any $y_v$.

## Sources

This single-subset formula is derived here with the [cofactor convention](interpolation-cofactor-determinant.md). See the [credits for the selected order](cofactor-identity-at-every-order.md#sources).
