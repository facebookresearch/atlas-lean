# All ordered minors of the Bessel order kernel are positive

Fix $x>0$. For real order $v$ put

$$
 B_x(v)=\frac12\int_0^\infty e^{-x(t+t^{-1})/2}\,t^{v-1}\,dt.
$$

This uses half the normalization of the archimedean Bessel kernel. For every $n\ge1$ and any two strictly increasing lists $a_1<\cdots<a_n$ and $b_1<\cdots<b_n$ of real orders,

$$
 \det\big[B_x(a_i+b_j)\big]_{i,j=1}^n>0.
$$

The two lists need not coincide. In particular, for every $v\in\mathbb R$ and $h>0$ one has the strict inequality $B_x(v)^2<B_x(v-h)B_x(v+h)$.

## Depends on

- [Matrices with positive minors](../../../LinearAlgebra/special-matrices/total-positivity/totally-positive-matrices/has-positive-minors.md)

## Proof depends on

- [Integrability of the Bessel integrand](integrable-on-exp-neg-mul-add-inv-mul-cp.md)
- [Rolle's theorem](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Related topics

- [Derivatives of the Bessel kernel](has-deriv-at-bessel-kernel-and-has-deriv.md): uses the full archimedean normalization and differentiates in the argument rather than comparing different orders.

## Expansion

A good expansion links:

- [Exponential sums have full column rank](../elementary-transcendental-functions/eq-zero-of-sum-mul-exp-eq-zero.md), for nonvanishing of the exponential determinant $\det[e^{a_is_j}]$ at distinct nodes;
- the Vandermonde determinant formula $\det[q_i^{\,j-1}]=\prod_{i<k}(q_k-q_i)$;
- the integral form of the Cauchy–Binet expansion: for a positive measure on $\mathbb R$ with all the needed moments finite, the $n\times n$ determinant of moments $\int f_ig_j$ equals $1/n!$ times the integral of $\det[f_i(s_j)]\det[g_i(s_j)]$ over $\mathbb R^n$;
- Fubini's and Tonelli's theorems for finite products of measures on $\mathbb R$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=214), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.5, (7.52)–(7.53), printed p. 202, for the convention used here: the second-kind Bessel function given by the integral of $e^{-x\cosh s}\cosh(vs)$ over $s>0$, there at order $v=d/2-1$, where $d$ is the spatial dimension.

- A. Belton, D. Guillot, A. Khare and M. Putinar, *Totally positive kernels, Pólya frequency functions, and their transforms*, J. Anal. Math. **150** (2023), 83–158, doi:10.1007/s11854-022-0259-7. Proposition 7.4(2), arXiv:2006.16213v5, p. 32 (proof p. 34), gives strict positivity of the ordered minors because the exponential-moment measure has infinite support. The two-by-two inequality is the second-order case.
