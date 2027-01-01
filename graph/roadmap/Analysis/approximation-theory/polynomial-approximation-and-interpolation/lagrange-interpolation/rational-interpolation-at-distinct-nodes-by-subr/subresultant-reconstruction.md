# Reconstructing a rational interpolant from a subresultant

Over a field $K$, fix degree bounds $a,b\ge0$, put $\ell=a+b$, and prescribe values $y_i$ at $\ell+1$ distinct nodes $x_i\in K$ ($0\le i\le\ell$). Assume some $y_i\ne0$. Form the node polynomial $f(X)=\prod_{i=0}^{\ell}(X-x_i)$ and the unique polynomial $g$ of degree at most $\ell$ with $g(x_i)=y_i$ at every node.

Use the subresultants $S_j=\operatorname{Sres}_j(f,g)$ with degree slots $\ell+1$ and $\ell$ (pad the coefficients of $g$ by zeros if necessary). In the determinantal Bézout identity $S_j=F_j f+G_j g$, use the cofactor $G_j$ belonging to $g$. More explicitly, the ordered rows in the determinant for $S_j$ correspond to $X^{\ell-j-1}f,\ldots,f$ and $X^{\ell-j}g,\ldots,g$, omitting an empty block. Each row records the coefficients at powers $2\ell-j,\ldots,j+1$ in descending order, then the row polynomial as its last entry. For $G_j$, keep the coefficient columns and replace the last entry of an $f$-row by zero and that of an $X^kg$-row by $X^k$. In particular $S_\ell=g$ and $G_\ell=1$.

Assume some $S_j\ne0$ for $0\le j\le a$, and choose the largest such index $d$. Then $\deg G_d\le b$. A rational interpolant with the prescribed bounds exists if and only if $G_d(x_i)\ne0$ for **every** $0\le i\le\ell$. When it exists it is $S_d/G_d$, with $S_d$ and $G_d$ relatively prime.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [First barycentric formula](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/first-barycentric-formula.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [The subresultant determinant of two univariate polynomials](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/shifted-determinant.md)

## Proof depends on

- [The Euclidean criterion for rational interpolation at distinct nodes](euclidean-criterion-for-rational-interpolation.md)
- [Coefficient minors and the degree bound for a subresultant](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/coefficient-minors.md), `Matrix.det_succ_column` and `Matrix.det_updateCol_eq_zero`
- `Matrix.linearIndependent_row_iff_isUnit` and `Matrix.isUnit_iff_isUnit_det`
- [The factor theorem for a linear polynomial](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [Uniqueness of a bounded-degree rational interpolant](uniqueness-at-distinct-nodes.md)

## Expansion

Missing results: nonvanishing of $S_u$ and vanishing of $S_p$ for $u<p<v-1$ at successive remainder degrees $v>a\ge u$, and proportionality of $(S_d,G_d)$ to the Euclidean stopping pair by a common nonzero scalar, including when the stopping remainder is $g$.

## Related results

- [A subresultant has a polynomial combination with bounded cofactor degrees](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/bounded-cofactors.md): existence of bounded cofactors for proper orders, without specifying the determinant for the denominator.
- [Polynomial remainder sequences up to scalar factors](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/remainder-sequence.md)
- [Missing subresultant orders at a drop in remainder degree](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/vanishing-between-remainders.md): the strict gap for ordinary subresultants.

## Sources

- Carlos D’Andrea, Teresa Krick and Agnes Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*, arXiv:1211.6895v3, 22 March 2014](https://arxiv.org/abs/1211.6895v3), identified on the record as the revision accepted by the *Journal of Symbolic Computation*. [§1, problem (1), p. 1](https://arxiv.org/pdf/1211.6895v3#page=1); [§2, (3)–(6), pp. 3–4](https://arxiv.org/pdf/1211.6895v3#page=3) and [Theorem 2.2 and its proof, pp. 4–5](https://arxiv.org/pdf/1211.6895v3#page=4), for simple nodes. The printed test on p. 4 starts at index 1. The [concluding equivalence and Theorem 3.1, p. 5](https://arxiv.org/pdf/1211.6895v3#page=5) include index 0. [Journal edition, volume 68 (2015), pp. 72–83](https://doi.org/10.1016/j.jsc.2014.08.008) (not read; unverified).
- Mathlib, [`Matrix.det_succ_column`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L814-L819), [`Matrix.det_updateCol_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L411-L412), [`Matrix.linearIndependent_row_iff_isUnit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L363-L366), [`Matrix.isUnit_iff_isUnit_det`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L125-L126).
