# Positive definite Hankel matrices of interval moments

Let $\mu$ be a finite positive Borel measure with infinite support contained in $[a,b]$, where $a<b$. For an integer $n\ge0$ put $H=(\int t^{i+j}\,d\mu(t))_{0\le i,j\le n}$. Then $H$ is real symmetric positive definite. In fact for every nonzero $c\in\mathbb R^{n+1}$,

$$
c^{\mathsf T} H c=\int\left(\sum_{i=0}^n c_i t^i\right)^2\,d\mu(t)>0.
$$

## Depends on

- [Positive mass in every neighbourhood](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md) characterizes points of the support.
- [Finite Hankel matrix](../../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md) of size $n+1$.
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md) over the reals with the identity involution.

## Proof depends on

- [The number of roots is bounded by the degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md) for a nonzero polynomial.
- Real polynomials are continuous and bounded on a compact interval, hence integrable there for a finite measure. Integration commutes with finite linear combinations.
- [The support of a measure on a hereditarily Lindelöf space is conull](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/support-of-a-measure-is-conull.md) applies on the real line, which is second countable.
- A nonnegative integrable function bounded below by a positive constant on a measurable set of positive measure has positive integral.

## Expansion

Check the measure hypotheses in the source. Find a support point outside the finite root set and pass to a neighbourhood on which the square stays bounded away from zero.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), for orthogonal polynomials with a measure.
