# Uniqueness of a bounded-degree rational interpolant

Let $K$ be a field, let $a,b\ge0$ be integers, and set $\ell=a+b$. Fix pairwise distinct nodes $x_0,\ldots,x_\ell\in K$ and prescribed values $y_0,\ldots,y_\ell\in K$. A solution is a rational function represented by $A/B$ with $A,B\in K[X]$, $\deg A\le a$, $\deg B\le b$, and

$$B(x_i)\ne0,\qquad A(x_i)=y_i B(x_i)\quad(0\le i\le\ell).$$

There is at most one such element of $K(X)$. Thus two admissible pairs $(A_1,B_1)$ and $(A_2,B_2)$ satisfy $A_1B_2=A_2B_1$; the polynomial pairs themselves need not be equal. If all the data values are zero, the zero rational function, represented by $0/1$, is the solution.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): use the usual degree and evaluation in $K[X]$, with the zero polynomial allowed under either degree bound.
- [Fraction classes of an integral domain form a field](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md): here $K(X)$ is the fraction field of $K[X]$.

## Proof depends on

- [Degree bound for a product of polynomials](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-bound-for-a-product-of-polynomials.md): each cross product has degree at most $a+b$.
- [Evaluation of a polynomial product](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/evaluation-of-a-polynomial-product.md): both cross products have value $y_i B_1(x_i)B_2(x_i)$ at the $i$th node.
- [Lagrange interpolation over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md): uniqueness of a polynomial of degree less than the number of distinct nodes, applied to the two cross products.
- [Equality of polynomial fractions by cross multiplication](../../../../../FieldTheory/transcendental-extensions/equality-of-polynomial-fractions.md): the denominators are nonzero polynomials since they are nonzero at the first node.

## Related results

- [The Lagrange interpolant matches the function at the nodes](../eval-interpolant-at-node.md), for the real polynomial interpolation case.

## Sources

- Carlos D’Andrea, Teresa Krick and Agnes Szanto, *Subresultants, Sylvester sums and the rational interpolation problem*, [arXiv:1211.6895v3, 22 March 2014](https://arxiv.org/abs/1211.6895v3), identified on that record as the revised version accepted by the *Journal of Symbolic Computation*. See [§1, problem (1) and the uniqueness observation, p. 1](https://arxiv.org/pdf/1211.6895v3#page=1), [§2, proof of Proposition 2.1, pp. 2–3](https://arxiv.org/pdf/1211.6895v3#page=2) for the cross products at simple nodes, and [p. 3, after the definition of the interpolation polynomial](https://arxiv.org/pdf/1211.6895v3#page=3) for zero data. The conclusion here concerns rational functions, not normalized pairs. [Journal edition, volume 68 (2015), pp. 72–83](https://doi.org/10.1016/j.jsc.2014.08.008) (not read; unverified).
- Mathlib, [degree bound on a product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L399-L400 "Polynomial.degree_mul_le_of_le"), [evaluation of a product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L609-L610 "Polynomial.eval_mul") and [characterization of the interpolating polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L374-L379 "Lagrange.eq_interpolate_iff").
