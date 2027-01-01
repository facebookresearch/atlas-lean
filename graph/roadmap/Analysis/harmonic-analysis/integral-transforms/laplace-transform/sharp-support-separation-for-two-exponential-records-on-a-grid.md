# Sharp support separation for two exponential records on a grid

Let $k,\ell\ge 0$ be integers and let

$$
F(d)=\sum_{i=1}^k w_i e^{-T_i d},\qquad
G(d)=\sum_{j=1}^{\ell} v_j e^{-S_j d}.
$$

The rates are real and distinct within each sum. The two sets of rates may overlap. All coefficients are nonzero real numbers, and an empty sum is zero. Fix $d_0\in\mathbb R$ and $h>0$.

If $F(d_0+mh)=G(d_0+mh)$ for every integer $0\le m < k+\ell$, then $k=\ell$ and the pairs $(T_i,w_i)$ and $(S_j,v_j)$ agree up to permutation. For $k=\ell=0$ the sample condition is empty.

In particular, the values at any $2k$ equally spaced points determine the rates and coefficients of a sum with at most $k$ terms among all such sums, and suffice to reconstruct them.

This sample count is sharp even for positive coefficients. For every $k\ge 1$, every such $d_0,h$, and any $2k$ real rates $R_1 < \cdots < R_{2k}$, there exist positive coefficients for two sums of $k$ terms each with $T_i=R_{2i-1}$ and $S_i=R_{2i}$ such that

$$
F(d_0+mh)-G(d_0+mh)=
\begin{cases}
0 & 0\le m\le 2k-2,\\
1 & m=2k-1.
\end{cases}
$$

The coefficients need not sum to one.

## Depends on

None.

## Proof depends on

- [Unknown order reconstruction for signed real exponential samples](unknown-order-reconstruction-for-signed-real-exponential-samples.md), for recovery from the common upper bound on the number of terms.
- [Vandermonde determinant](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md), for separation on the union of the two supports.
- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- [Coefficient of index m − 1 of a polynomial of degree below m from its values at m distinct nodes](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/coefficient-of-a-polynomial-from-its-values.md), for the interlacing construction.

## Sources

The separation bound and the sharpness construction are derived here.

- G. de Prony, *Essai expérimental et analytique*, Journal de l'École Polytechnique 1 (1795), second cahier (Floréal and Prairial, year III), from p. 24, first part, on interpolation (not read; unverified), for the recovery of a sum of exponentials from equally spaced values.
