# Reconstructing a rational interpolant from a subresultant

Over a field $K$, fix degree bounds $a,b\ge0$, put $\ell=a+b$, and prescribe values $y_i$ at $\ell+1$ distinct nodes $x_i\in K$ ($0\le i\le\ell$). Assume some $y_i\ne0$. Form the node polynomial $f(X)=\prod_{i=0}^{\ell}(X-x_i)$ and the unique polynomial $g$ of degree at most $\ell$ with $g(x_i)=y_i$ at every node.

Use the subresultants $S_j=\operatorname{Sres}_j(f,g)$ with degree slots $\ell+1$ and $\ell$ (pad the coefficients of $g$ by zeros if necessary). In the determinantal Bézout identity $S_j=F_j f+G_j g$, use the cofactor $G_j$ belonging to $g$. More explicitly, the ordered rows in the determinant for $S_j$ correspond to $X^{\ell-j-1}f,\ldots,f$ and $X^{\ell-j}g,\ldots,g$, omitting an empty block. Each row records the coefficients at powers $2\ell-j,\ldots,j+1$ in descending order, then the row polynomial as its last entry. For $G_j$, keep the coefficient columns and replace the last entry of an $f$-row by zero and that of an $X^kg$-row by $X^k$. In particular $S_\ell=g$ and $G_\ell=1$.

Assume some $S_j\ne0$ for $0\le j\le a$, and choose the largest such index $d$. Then $\deg G_d\le b$. A rational interpolant with the prescribed bounds exists if and only if $G_d(x_i)\ne0$ for **every** $0\le i\le\ell$. When it exists it is $S_d/G_d$, with $S_d$ and $G_d$ relatively prime.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [First barycentric formula](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/first-barycentric-formula.md), for the node polynomial and the Lagrange polynomial over a field.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [The Euclidean algorithm for a pair of elements](../../../../../RingTheory/factorization-domains/euclidean-domains/euclidean-algorithm.md), for the remainder sequence in the reconstruction argument.
- [Bézout’s identity for a greatest common divisor](../../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)
- [Uniqueness of a bounded-degree rational interpolant](uniqueness-of-the-interpolating-rational-function.md), to identify the rational function once its values and degree bounds are verified.

## Expansion

Formalize the distinct-node case of D’Andrea–Krick–Szanto, Theorem 2.2 (pp. 4–5), using the extended Euclidean criterion recalled in Theorem 2.3 and the subresultant gap comparison.

## Related results

- [The subresultant determinant of two univariate polynomials](https://github.com/facebookresearch/atlas-lean/blob/751f34e2e56ee3bef0255384959aae62950c8c36/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/shifted-determinant.md)
- [A subresultant has a polynomial combination with bounded cofactor degrees](https://github.com/facebookresearch/atlas-lean/blob/751f34e2e56ee3bef0255384959aae62950c8c36/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/bounded-cofactors.md)
- [Polynomial remainder sequences up to scalar factors](https://github.com/facebookresearch/atlas-lean/blob/751f34e2e56ee3bef0255384959aae62950c8c36/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/remainder-sequence.md)
- [Missing subresultant orders at a drop in remainder degree](https://github.com/facebookresearch/atlas-lean/blob/751f34e2e56ee3bef0255384959aae62950c8c36/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/vanishing-between-remainders.md)

## Sources

- C. D’Andrea, T. Krick and A. Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*](https://arxiv.org/pdf/1211.6895v3), arXiv:1211.6895v3 (22 March 2014), §2, equations (3)–(6), pp. 3–4, and Theorem 2.2 with its proof, pp. 4–5. The concluding equivalence on p. 5 tests all nodes, including the node indexed by zero. Published in *Journal of Symbolic Computation* 68 (2015), 72–83.
