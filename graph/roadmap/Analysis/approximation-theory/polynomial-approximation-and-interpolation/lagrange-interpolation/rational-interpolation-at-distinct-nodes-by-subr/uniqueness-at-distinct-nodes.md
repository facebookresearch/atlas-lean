# Uniqueness of a bounded-degree rational interpolant

Let $K$ be a field, let $a,b\ge0$ be integers, and set $\ell=a+b$. Fix pairwise distinct nodes $x_0,\ldots,x_\ell\in K$ and prescribed values $y_0,\ldots,y_\ell\in K$. A solution is a rational function represented by $A/B$ with $A,B\in K[X]$, $\deg A\le a$, $\deg B\le b$, and

$$B(x_i)\ne0,\qquad A(x_i)=y_i B(x_i)\quad(0\le i\le\ell).$$

There is at most one such element of $K(X)$. Thus two admissible pairs $(A_1,B_1)$ and $(A_2,B_2)$ satisfy $A_1B_2=A_2B_1$; the polynomial pairs themselves need not be equal. If all the data values are zero, the zero rational function, represented by $0/1$, is the solution.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Expansion

Formalize the distinct-node cross-multiplication argument of D’Andrea–Krick–Szanto, Proposition 2.1 (pp. 2–3).

## Related results

- [The Lagrange interpolant matches the function at the nodes](../eval-interpolant-at-node.md), for the real polynomial interpolation case.

## Sources

- C. D’Andrea, T. Krick and A. Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*](https://arxiv.org/pdf/1211.6895v3), arXiv:1211.6895v3 (22 March 2014), §1, problem (1), p. 1; §2, the proof of Proposition 2.1 (pp. 2–3) restricted to simple nodes, and the all-zero observation on p. 3. Published in *Journal of Symbolic Computation* 68 (2015), 72–83.
