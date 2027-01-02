# Zeros of orthogonal polynomials for an interval measure

Let $\mu$ be a finite positive Borel measure with infinite support contained in $[a,b]$, where $a<b$. For each integer $n\ge1$ there is a unique monic real polynomial $Q_n$ of degree $n$ orthogonal to all polynomials of smaller degree for $\mu$, meaning

$$
\int Q_n(t)h(t)\,d\mu(t)=0\qquad(h\in\mathbb R[X],\ \deg h<n).
$$

Every nonzero real polynomial of degree at most $n$ satisfying this condition is a nonzero scalar multiple of $Q_n$ and has $n$ distinct simple zeros in $(a,b)$.

## Depends on

- [Positive mass in every neighbourhood](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md) characterizes points of the support.
- [Orthogonal polynomial for a weight](../../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md) gives the density case of this definition; no density is assumed here.

## Proof depends on

- [Positive definite Hankel matrices of interval moments](positive-definite-hankel-matrices-of-interval-moments.md) gives the invertible linear system for the lower coefficients.
- [The number of roots is bounded by the degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md) for a nonzero polynomial.
- A real polynomial can change sign only at a root, and does so there exactly for odd multiplicity.
- The sign argument for [zeros of orthogonal polynomials](../../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/zeros-of-orthogonal-polynomials.md) uses positive mass near a nonzero support value here in place of a weight density.

## Expansion

Check the support convention in the source. Test against the product of the linear factors at the interior sign changes, each taken just once.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), for orthogonal polynomials with a measure.
