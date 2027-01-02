# Power sums freely generate the complex symmetric functions

For $d\ge 0$, let $\Lambda_d$ consist of sequences $(f_N)_{N\ge 1}$ of
symmetric homogeneous polynomials of degree $d$ in $N$ variables over
$\mathbb C$, with

$$
f_{N+1}(x_1,\ldots,x_N,0)=f_N(x_1,\ldots,x_N).
$$

Write $\Lambda=\bigoplus_{d\ge 0}\Lambda_d$ for the graded algebra of
symmetric functions, with multiplication in each number of variables.
For every $i\ge 1$, define $p_i\in\Lambda_i$ by
$(p_i)_N=\sum_{j=1}^N x_j^i$.

Giving $T_i$ weight $i$, the map

$$
\mathbb C[T_1,T_2,\ldots]\longrightarrow\Lambda,
\qquad T_i\longmapsto p_i
$$

is an isomorphism of graded $\mathbb C$-algebras. In particular each
homogeneous symmetric function of degree $d$ has a unique expression
as a polynomial of weight $d$ in $p_1,\ldots,p_d$, with just constants
in degree zero.

## Depends on

- [Symmetry under permutation of variables](symmetric-polynomial.md)
- [Power-sum polynomials](power-sums.md)
- [Homogeneity for a choice of variable weights](../weighted-homogeneous-components/weighted-homogeneity.md)

## Proof depends on

- [Elementary symmetric polynomials](elementary-polynomials.md)
- [The fundamental theorem of symmetric polynomials](fundamental-theorem.md)
- [Newton’s identities for elementary polynomials and power sums](newton-identities.md)
- [Homogeneous weights add under multiplication](../weighted-homogeneous-components/weight-of-a-product.md)
- [Reconstructing a polynomial from its weighted components](../weighted-homogeneous-components/reconstruction.md)
- [Coefficients of a weighted component](../weighted-homogeneous-components/coefficient-test.md), to separate different weights after substituting the power sums.

## Expansion

In weight $d$, compare the expressions in $N$ and $N+1$ variables once
$N\ge d$. Distinguish this stabilization in each degree from allowing
infinite sums of different degrees.

## Sources

The stable presentation is derived here from the finite-variable fundamental
theorem and Newton’s identities.
