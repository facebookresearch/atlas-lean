# Sums of k exponentials are determined by 2k equally spaced values

Let $k,l\ge0$, let $T_1,\dots,T_k$ be distinct real numbers and $S_1,\dots,S_l$ distinct real numbers, and let $w_1,\dots,w_k$ and $v_1,\dots,v_l$ be nonzero real numbers. Put

$$
F(d)=\sum_{i=1}^kw_ie^{-T_id},\qquad G(d)=\sum_{j=1}^lv_je^{-S_jd}.
$$

1. Let $d_0\in\mathbb R$ and $h>0$. If $F(d_0+mh)=G(d_0+mh)$ for $m=0,1,\dots,k+l-1$, then $k=l$, and the pairs $(T_i,w_i)$ are the pairs $(S_j,v_j)$ in some order.
2. So a sum of at most $k$ exponentials with nonzero coefficients is determined, among all such sums, by its values at any $2k$ equally spaced points.
3. The number $2k$ cannot be replaced by $2k-1$, not even for positive coefficients: for every $k\ge1$, $d_0\in\mathbb R$, $h>0$ and all numbers $R_1<\dots<R_{2k}$ there are positive $w_1,\dots,w_k,v_1,\dots,v_k$ such that the sums with $T_i=R_{2i-1}$ and with $S_i=R_{2i}$ have the same values at $d_0,d_0+h,\dots,d_0+(2k-2)h$.

## Depends on

None.

## Proof depends on

- [Vandermonde determinant](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md)
- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md), for assertion 3

## Expansion

A good expansion adds a page for the method of the cited essay, which computes the rates as the roots of a polynomial, whose coefficients solve a linear system with the $2k$ values.

## Sources

- G. de Prony, *Essai expérimental et analytique*, Journal de l'École Polytechnique 1 (1795), second cahier (Floréal and Prairial, year III), from p. 24, first part, on interpolation (not read; unverified), for the recovery of a sum of exponentials from equally spaced values.
- The form given here and its proof are derived here.
