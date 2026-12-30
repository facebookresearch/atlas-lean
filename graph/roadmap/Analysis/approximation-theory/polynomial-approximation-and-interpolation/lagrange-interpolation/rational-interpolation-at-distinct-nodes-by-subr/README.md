# Rational interpolation at distinct nodes by subresultants

Given values at distinct elements of a field, a bound on the numerator and denominator degrees can force uniqueness without guaranteeing existence. The denominator must not vanish at a node. The articles below describe the algebraic test for existence and give an explicit formula from the node values.

- [Uniqueness of a bounded-degree rational interpolant](uniqueness-at-distinct-nodes.md)
- [The Euclidean criterion for rational interpolation at distinct nodes](euclidean-criterion-for-rational-interpolation.md)
- [Polynomial equality from agreement at distinct nodes](polynomial-equality-at-distinct-nodes.md)
- [Reconstructing a rational interpolant from a subresultant](subresultant-reconstruction.md)
- [Sylvester’s single sum for the interpolation subresultant](subresultant-single-sum.md)
- [The interpolation cofactor determinant](interpolation-cofactor-determinant.md)
- [The denominator sum over node subsets](interpolation-denominator-sum.md)
- [Lagrange columns for the interpolation cofactor](lagrange-columns-for-the-interpolation-cofactor.md)
- [The cofactor for data supported on one subset](cofactor-for-data-supported-on-one-subset.md)
- [Sylvester’s single sum for the interpolation cofactor at every order](cofactor-identity-at-every-order.md)
- [A node test for rational interpolation by subset sums](subset-sum-node-test.md)

## Related results

- [Lagrange interpolant](../eval-interpolant.md), the polynomial interpolant for real data.
- [The Lagrange interpolant matches the function at the nodes](../eval-interpolant-at-node.md)
- [Barycentric weights](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/barycentric-weights.md)
- [First barycentric formula](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/first-barycentric-formula.md), the field-valued polynomial basis formula.
- [The subresultant determinant of two univariate polynomials](https://github.com/facebookresearch/atlas-lean/blob/751f34e2e56ee3bef0255384959aae62950c8c36/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/shifted-determinant.md)
- [A subresultant has a polynomial combination with bounded cofactor degrees](https://github.com/facebookresearch/atlas-lean/blob/751f34e2e56ee3bef0255384959aae62950c8c36/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/bounded-cofactors.md)
- [Missing subresultant orders at a drop in remainder degree](https://github.com/facebookresearch/atlas-lean/blob/751f34e2e56ee3bef0255384959aae62950c8c36/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/vanishing-between-remainders.md)

## Sources

- C. D’Andrea, T. Krick and A. Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*](https://arxiv.org/pdf/1211.6895v3), arXiv:1211.6895v3 (22 March 2014), §§1–3, problem (1), Proposition 2.1, Theorem 2.2 and Theorem 3.1 (pp. 1–6). Published in *Journal of Symbolic Computation* 68 (2015), 72–83.
