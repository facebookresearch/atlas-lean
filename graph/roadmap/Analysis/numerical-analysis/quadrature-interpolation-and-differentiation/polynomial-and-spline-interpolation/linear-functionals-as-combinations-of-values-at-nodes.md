# A linear functional on polynomials of degree below s is a unique combination of values at s distinct nodes

Let $K$ be a field, let $s\ge1$, let $c_1,\dots,c_s\in K$ be distinct, and let

$$
\ell_j=\prod_{i\ne j}\frac{x-c_i}{c_j-c_i}\in K[x]\qquad(j=1,\dots,s)
$$

be the Lagrange basis polynomials for these nodes, with $\ell_1=1$ for $s=1$. The denominators are nonzero, as the nodes are distinct, so $\ell_j$ is defined; it has degree $s-1$, $\ell_j(c_j)=1$ and $\ell_j(c_i)=0$ for $i\ne j$. Let $P_s$ be the vector space of the polynomials in $K[x]$ of degree at most $s-1$, with $0$ included, and let $\lambda:P_s\to K$ be a linear map.

1. There is exactly one $(w_1,\dots,w_s)\in K^s$ with

    $$
    \lambda(r)=\sum_{j=1}^sw_j\,r(c_j)\qquad\text{for all }r\in P_s ,
    $$

    and it is given by $w_j=\lambda(\ell_j)$.
2. A vector $(w_1,\dots,w_s)\in K^s$ satisfies this if and only if it solves the linear system

    $$
    \sum_{j=1}^sw_jc_j^{k-1}=\lambda(x^{k-1})\qquad(k=1,\dots,s),
    $$

    with the convention $0^0=1$. The matrix of the system is the transposed Vandermonde matrix of the nodes, which is invertible.

For $K=\mathbb R$ and $\lambda(r)=\int_a^br(x)\,dx$ the $w_j$ are the weights of the [interpolatory quadrature rule](../numerical-quadrature/interpolatory-quadrature.md) with these nodes for the weight function $1$, if the nodes lie in $[a,b]$.

## Depends on

- [Evaluated Lagrange basis polynomial](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md), the same formula for real nodes
- [Linear map](../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [Polynomial equality from agreement at distinct nodes](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/rational-interpolation-at-distinct-nodes-by-subr/polynomial-equality-at-distinct-nodes.md), for item 1
- [Vandermonde determinant](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md), for the last sentence of item 2, with the equality of the determinants of a square matrix and of its transpose (`Matrix.det_transpose` in Mathlib)

## Expansion

- Source check: look for the statement for a general linear functional in a textbook on numerical analysis; the source below has it for integrals.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.2, for the weights of a quadrature rule as integrals of the Lagrange basis polynomials, as background. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
- The statement for a general linear functional and its proof are derived here.
