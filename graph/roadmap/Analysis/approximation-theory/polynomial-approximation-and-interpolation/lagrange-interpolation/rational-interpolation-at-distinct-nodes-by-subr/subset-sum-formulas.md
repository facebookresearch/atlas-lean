# Subset sums for the numerator and denominator of a rational interpolant

Let $K$ be a field and $a,b\ge0$ integers, with $\ell=a+b$. Let $X$ consist of $\ell+1$ distinct elements of $K$ and let $y_u\in K$ be the prescribed value at each $u\in X$, not all zero. For finite sets put $R(U,V)=\prod_{u\in U,\,v\in V}(u-v)$, and write $t$ in place of $\{t\}$ when $t$ is an indeterminate. Empty products are one.

For $0\le j\le a$ put

$$A_j(t)=\sum_{\substack{U\subseteq X\\ |U|=j}}\frac{R(t,U)\,\prod_{v\in X\setminus U}y_v}{R(X\setminus U,U)}.$$

Suppose at least one $A_j$ is a nonzero polynomial, and let $d$ be the largest such $j$. Define

$$B_d(t)=\sum_{\substack{V\subseteq X\\ |V|=\ell-d}}\frac{R(V,t)\,\prod_{v\in V}y_v}{R(V,X\setminus V)}.$$

The denominators inside the sums are nonzero scalars because the nodes are distinct. The resulting polynomial $B_d$ has degree at most $b$. A rational function with numerator and denominator degrees at most $a$ and $b$, respectively, fits the data if and only if $B_d(u)\ne0$ for every $u\in X$. In that case the interpolant is $A_d/B_d$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Reconstructing a rational interpolant from a subresultant](subresultant-reconstruction.md)
- [First barycentric formula](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/first-barycentric-formula.md), for the polynomial $g$ with the prescribed values used in the single-sum argument.

## Expansion

Formalize the two Sylvester single-sum evaluations and their use in the node test of D’Andrea–Krick–Szanto, Theorem 3.1 (pp. 5–6).

## Related results

- [Barycentric weights](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/barycentric-weights.md)
- [A subresultant has a polynomial combination with bounded cofactor degrees](https://github.com/facebookresearch/atlas-lean/blob/751f34e2e56ee3bef0255384959aae62950c8c36/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/bounded-cofactors.md)

## Sources

- C. D’Andrea, T. Krick and A. Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*](https://arxiv.org/pdf/1211.6895v3), arXiv:1211.6895v3 (22 March 2014), §3, Theorem 3.1 and its proof, pp. 5–6; its introduction notes the earlier expression in Lascoux’s work. Published in *Journal of Symbolic Computation* 68 (2015), 72–83.
