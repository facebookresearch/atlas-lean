# Exact quadrature with the left endpoint prescribed

Let $\mu$ be a finite positive Borel measure with infinite support contained in $[a,b]$, where $a<b$. Let $n\ge1$ and let $p$ be a nonzero real polynomial of degree at most $n$ satisfying

$$
\int (t-a)p(t)h(t)\,d\mu(t)=0\quad\text{for all real polynomials }h\text{ of degree less than }n.
$$

Take $t_0=a$ and let $t_1,\ldots,t_n$ be the distinct interior zeros of $p$. Let $l_i$ be the real polynomial of degree at most $n$ with $l_i(t_j)=\delta_{ij}$. For every real polynomial $f$ of degree at most $2n$,

$$
\int f\,d\mu=\sum_{i=0}^n w_i f(t_i),\qquad
w_i=\int l_i\,d\mu=\int l_i^2\,d\mu>0.
$$

## Depends on

- [Positive mass in every neighbourhood](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md) characterizes points of the support.
- [Evaluated Lagrange basis polynomial](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md) at distinct real nodes.
- The measure with density $t-a$ relative to $\mu$ integrates $h$ as $\int (t-a)h(t)\,d\mu(t)$.

## Proof depends on

- [Zeros of orthogonal polynomials for an interval measure](zeros-of-polynomials-orthogonal-for-an-interval-measure.md) applies to $(t-a)\,d\mu(t)$, which retains all support points strictly above $a$.
- [Degree gives Euclidean division over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md) with divisor $(X-a)p(X)$.
- [The number of roots is bounded by the degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md) for a nonzero polynomial.
- [Positive definite Hankel matrices of interval moments](positive-definite-hankel-matrices-of-interval-moments.md) gives strict positivity for the integral of a nonzero square.

## Expansion

Check the prescribed-node convention in the source. Interpolate the remainder after division and apply exactness to each squared cardinal polynomial.

## Sources

- B. Simon, *The Christoffel–Darboux kernel*, arXiv:0806.1528v1, for the variational and quadrature setting.
