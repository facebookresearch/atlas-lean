# Smooth tests for weak convergence at an archimedean place

Let $X$ be a projective variety over a number field $K$ and fix an embedding
$\sigma:K\hookrightarrow\mathbb C$. Give $Y=X_\sigma(\mathbb C)$ its complex
topology. A **smooth test** on $Y$ is a real function that extends to a smooth
real function on some complex projective manifold in which $Y$ is embedded.
The variety $X$ need not be smooth.

For every continuous $g:Y\to\mathbb R$ and every $\varepsilon>0$ there is a
smooth test $f$ with $\sup_{y\in Y}|g(y)-f(y)|<\varepsilon$.

In particular, let $\mu_n$ be the uniform probability measures on the finite
Galois orbits of a sequence of points of $X(\overline K)$, viewed in $Y$ via
an extension of $\sigma$ to $\overline K$. Let $\mu$ be a Borel probability
measure on $Y$. If

$$
\lim_{n\to\infty}\int_Y f\,d\mu_n=\int_Y f\,d\mu
$$

for every smooth test $f$, then the same limit holds for every continuous
real function on $Y$.

## Depends on

- [Projective zero loci](../../../../Topology/topological-spaces/topology-of-projective-spaces/zero-locus.md)
- [Quotient topology on projective space](../../../../Topology/topological-spaces/topology-of-projective-spaces/quotient-topology-on-projective-space.md)
- [Continuous maps](../../../../Topology/topological-spaces/continuous-map.md)
- [Map of class C^n between charted spaces](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md), for smooth real functions on a complex manifold.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Compactness of projective zero loci](../../../../Topology/topological-spaces/topology-of-projective-spaces/is-compact-zero-locus.md)
- [Mk eq mk iff forall dual](../../../../Topology/topological-spaces/topology-of-projective-spaces/mk-eq-mk-iff-forall-dual.md), for the functions
  $|\ell(z)|^2/|z|^2$ with $\ell$ a linear form, which separate the points of projective space.
- [Stone–Weierstrass: point-separating subalgebras are dense](../../../../Topology/function-spaces/stone-weierstrass-theorem/point-separating-subalgebras-are-dense.md)
- [Continuity and compact support give integrability](../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Additivity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae
  173 (2008), 603–649, arXiv:math/0612424v2, §3.1, pp. 32–34 (geometric orbits and
  weak convergence), and §3.2, p. 36, before Lemma 3.3 (smooth tests, uniform
  approximation and the reduction to these tests).
