# Initial growth of a semigroup and the numerical abscissa

Let $T(t)=e^{tA}$, $t\ge 0$, be a strongly continuous semigroup on a nonzero complex Hilbert space $H$, with closed linear generator $A:D(A)\subseteq H\to H$. Use the underlying real normed space of $H$ for the generator limit: $D(A)$ consists of the vectors $x$ for which $(T(t)x-x)/t$ converges in norm as $t\downarrow 0$, and $Ax$ is that limit.

Assume that the real parts in the numerical range have a finite supremum, called the **numerical abscissa**:

$$
\omega(A)=\sup_{\substack{x\in D(A)\\ \|x\|=1}}\operatorname{Re}\langle x,Ax\rangle < +\infty.
$$

Then the operator norm of the semigroup has right derivative $\omega(A)$ at zero:

$$
\lim_{t\downarrow 0}\frac{\|e^{tA}\|-1}{t}=\omega(A).
$$

## Depends on

- [Hilbert space](../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded operators and the operator norm](bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Strongly continuous semigroups of operators](bounded-operators/invariant-subspaces-and-orbits/chaotic-semigroups-and-operators/is-czero-semigroup.md)
- [Domain of the generator](../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/generator-domain.md)
- [Generator at a vector](../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at.md)
- [Closedness of a partial linear map](spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)

## Proof depends on

- [Heine–Borel theorem](../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for the orbit norms on a compact time interval
- [Uniform boundedness principle](bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [Strong measurability](../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strongly-measurable.md)
- [Bochner integral](../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Interval integrability of the Duhamel integrand](../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/interval-integrable-duhamel-integrand.md), with the identity semigroup and the continuously extended orbit as forcing
- [Continuous linear maps commute with interval integrals](../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)
- [Derivative of an interval integral at the upper endpoint](../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Integral of a derivative on an ordered interval](../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Normalizing a nonzero vector gives a unit vector](spectral-theory/numerical-range-and-numerical-radius/norm-normalize.md)
- [Fréchet derivative of the norm at a nonzero point](../hilbert-spaces/derivatives-of-the-norm/has-fderiv-at-norm.md)
- [Strict derivative of the squared norm](../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)
- [Fréchet chain rule](../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Product rule](../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Derivative of an exponential curve](../ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md), with the real numbers as the algebra
- [Mean value theorem for real functions](../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Continuous maps agreeing on a dense set agree everywhere](../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)

## Related topics

- [Numerical range of a matrix](spectral-theory/numerical-range.md) and [numerical range and numerical radius for bounded operators](spectral-theory/numerical-range-and-numerical-radius/README.md)
- [Contraction semigroups](strongly-continuous-contraction-semigroups.md) and [integral identities for their generators](integral-identities-for-semigroup-generators.md)
- [Pseudospectrum](../numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/pseudospectrum.md) and [Kreiss matrix theorem](../numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/kreiss-matrix-theorem.md)

## Sources

- L. N. Trefethen, [*Pseudospectra of Linear Operators*](https://people.maths.ox.ac.uk/trefethen/publication/PDF/1997_72.pdf), SIAM Review **39** (1997), 383–406, §1, p. 384 (operator and semigroup hypotheses), §5, p. 387 (semigroup notation) and p. 389, definition of $\omega(A)$ and equation (4), here for finite $\omega(A)$.
