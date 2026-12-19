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

- [Matrices with positive minors](../../../LinearAlgebra/special-matrices/total-positivity/totally-positive-matrices/has-positive-minors.md): the row and column orders are increasing independently; the claim is about all ordered square minors, not only principal minors.

## Proof depends on

- [Integrability of the Bessel integrand](integrable-on-exp-neg-mul-add-inv-mul-cp.md): with $t=e^s$ the integral becomes $B_x(v)=\int_{\mathbb R}e^{vs}\,dw_x(s)$, where $dw_x(s)=\tfrac12e^{-x\cosh s}\,ds$. Every real exponential moment is finite, and the density is strictly positive throughout the real line.
- [Rolle's theorem](../../real-functions/differential-calculus/rolle-theorem.md): for strictly increasing orders $a_i$, the determinant $D_a(s)=\det[e^{a_i s_j}]$ is positive whenever $s_1<\cdots<s_n$. For nonvanishing, a nonzero real linear combination of $k$ exponentials with distinct exponents and nonzero coefficients has at most $k-1$ distinct real zeros. This holds for $k=1$; for $k>1$ divide by the exponential of the least exponent, then differentiate. The derivative has $k-1$ nonzero terms; $k$ zeros before differentiation would force at least $k-1$ zeros of the derivative, contradicting induction. A singular matrix would provide a linear combination vanishing at all $n$ points. The sign of $D_a$ is therefore constant on the connected ordered chamber. At $s_j=j-1$ its value is the Vandermonde product $\prod_{i<k}(e^{a_k}-e^{a_i})>0$: the determinant as a polynomial in the last node has the preceding nodes as roots and the preceding determinant as leading coefficient, giving the product by induction.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): expand $D_a(s)D_b(s)$ and integrate in the $n$ variables with product measure $w_x^{\otimes n}$. Each term is absolutely integrable by the moment bound. Relabel the variables in each pair of permutation terms: their integral factors into $\prod_i B_x(a_i+b_{\sigma(i)})$ with the sign of the relative permutation $\sigma$, which occurs $n!$ times. Thus the target determinant is the integral of $D_aD_b$ divided by $n!$. This product is symmetric in the $s_j$; diagonals have zero product measure. The determinant is therefore the integral over the increasing chamber alone, and is strictly positive because both factors and the density are positive there. For the two-by-two inequality take both lists to be $((v-h)/2,(v+h)/2)$.

## Related topics

- [Derivatives of the Bessel kernel](has-deriv-at-bessel-kernel-and-has-deriv.md): uses the full archimedean normalization and differentiates in the argument rather than comparing different orders.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=214), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.5, (7.52)–(7.53), printed p. 202. In the free resolvent calculation these formulas give the $e^{-x\cosh s}\cosh(vs)$ integral for the second-kind Bessel function at $v=d/2-1$, where $d$ is the spatial dimension. Its integral over $s>0$ equals the symmetrized whole-line integral above by evenness of $\cosh s$. Here $B_x$ is specified by its integral for every real order; strict positivity of the ordered minors and the two-by-two inequality are deductions, not statements of those formulas.
