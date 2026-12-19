# Continuous functions with the mean-value property are smooth and harmonic

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be an open set and let $u : \Omega \to \mathbb{R}$ be continuous.
Suppose that $u$ has the mean-value property: for every $x \in \Omega$ and every $r > 0$ such that the closed
ball $\overline{B}_r(x)$ is contained in $\Omega$,

$$u(x) = \frac{1}{|B_r(x)|} \int_{B_r(x)} u(y) \, dy \qquad \text{and} \qquad u(x) = \frac{1}{|\partial B_r(x)|} \int_{\partial B_r(x)} u \, dS,$$

where $|B_r(x)|$ is the Lebesgue measure of the open ball, $dS$ is surface measure on the sphere
$\partial B_r(x)$ and $|\partial B_r(x)|$ is its total surface measure. Then $u \in C^\infty(\Omega)$ and
$\Delta u = 0$ on $\Omega$.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the class $C^\infty(\Omega)$.

## Proof depends on

- [Standard Friedrichs mollifier on Euclidean space](../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): $u$ equals its convolution with a radial mollifier near each point.
- [Mollification](../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md): the local convolution with the rescaled kernel.
- [Stokes’ theorem for a smooth manifold with boundary](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): Hunter uses the ball flux identity (2.4) after establishing smoothness.

## Related topics

- [Mean-value property of harmonic functions, and its converse](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): the converse for functions already known to be in $C^2(\Omega)$.

## Sources

- J. K. Hunter, *Notes on Partial Differential Equations*, lecture notes, University of California, Davis (revised 2014), Theorem 2.2, §2.1, p. 21, with the mean-value property (2.3) of Theorem 2.1, p. 20, and the averages (1.3), [author's copy](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf).
