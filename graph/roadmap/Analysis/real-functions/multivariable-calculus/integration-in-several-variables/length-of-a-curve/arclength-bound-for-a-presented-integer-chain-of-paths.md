# An arclength bound for an integer chain of plane paths

Write a chain as $\Gamma=\sum_{j=1}^k n_j\gamma_j$, with $n_j\in\mathbb Z$ and $\gamma_j:[a_j,b_j]\to\mathbb C$ continuous. Each path has a finite partition into $C^1$ pieces, with nonzero velocity on each piece, including its one-sided endpoint values. Let $f$ be complex-valued and continuous on the union of the path images. The contour integral uses the signed coefficients:

$$\int_\Gamma f(z)\,dz=\sum_{j=1}^k n_j\int_{a_j}^{b_j}f(\gamma_j(t))\gamma'_j(t)\,dt.$$

In contrast, the arclength integral for this presentation uses $|n_j|$. With the parameter integrals taken piece by piece,

$$\left|\int_\Gamma f(z)\,dz\right|\le \int_\Gamma |f(z)|\,|dz|=\sum_{j=1}^k |n_j|\int_{a_j}^{b_j}|f(\gamma_j(t))|\,|\gamma'_j(t)|\,dt.$$

In particular, if $|f|\le M$ on the path images, then $\big|\int_\Gamma f(z)\,dz\big|\le M\ell$, where $\ell=\sum_j |n_j|\int_{a_j}^{b_j}|\gamma'_j(t)|\,dt$ is the length counted with these multiplicities.

## Depends on

- [Complex integral along a piecewise smooth path](../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md): integrate on each smooth path with its given orientation.
- [Piecewise smooth path in the complex plane](../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/piecewise-smooth-plane-path.md): Lebl also requires nonzero velocity up to the one-sided endpoints.
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): each summand follows a continuous parametrized path; its parameter interval can be identified with the unit interval.
- [Partition of an interval](../../../integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md): the pieces are the intervals between consecutive partition points. The one-sided velocities on the two sides of a corner need not agree.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): on each closed parameter subinterval the derivative is continuous up to the two ends, using one-sided derivatives there.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity of the integrand is needed only on the trace, with its subspace topology.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): on each smooth piece integrate the product of the integrand and the complex velocity for the signed integral, or the integrand and the speed for the arclength integral.

## Proof depends on

- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): apply the integral triangle inequality on each smooth parameter interval. Summing first over pieces, then over paths, the finite triangle inequality replaces each integer coefficient by its absolute value.
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): if $|f|\le M$, bound $|f(\gamma_j(t))|\,|\gamma'_j(t)|$ by $M|\gamma'_j(t)|$ before summing the lengths with their nonnegative weights.

## Related topics

- [Length of a $C^1$ curve](curve-length-eq-integral-norm-deriv.md): identifies the speed integral with arclength.
- [ML estimate for contour integrals](../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md): compares a single smooth unit-interval path with a uniform bound on its speed. Here the right-hand side first integrates the actual speed weighted by the varying modulus of the integrand.
- [Length bound for a grid-contour integral](../../../../operator-algebras/banach-algebras-and-functional-calculus/riesz-integral/norm-to-cycle-integral-le-of-norm-le.md): the grid result counts surviving boundary edges after cancellation, rather than the absolute multiplicities of a given chain presentation.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=60), version 1.10 (November 5, 2026), §3.1: Definition 3.1.1, p. 52 (regular pieces); Definition 3.1.3, p. 53 (line integral); Proposition 3.1.8 and proof, pp. 57–58 (one path); Definition 3.1.9, pp. 58–59 (integer chains); Definition 3.1.13 and Proposition 3.1.14, p. 60 (arclength integral and triangle inequality for a chain).
- Pinned Mathlib: [interval integral triangle and domination inequalities](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L754-L767) and [finite sum triangle inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Basic.lean#L953-L957).
