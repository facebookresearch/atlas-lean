# Half-wave kernel directions away from the zero section

Let $(M,g)$ be a compact smooth Riemannian manifold without boundary, of
dimension $n\ge 1$. Let $P=\sqrt{-\Delta_g}$ be the nonnegative spectral
square root of the negative Laplace–Beltrami operator. Write $K(t,x,y)$ for
the distributional Schwartz kernel of $e^{itP}$ on $\mathbb R\times M\times M$,
with output variable $x$, input variable $y$ and Riemannian volume in $y$.

On the cotangent bundle with the zero section removed, let $G^s$ be the
Hamilton flow of $p(x,\xi)=|\xi|_g$, the norm for the dual metric. Its
restriction to unit covectors is the unit geodesic flow under the metric
identification of tangent and cotangent vectors.

Use the local Fourier transform with phase $-z\cdot\zeta$ in the definition
of the wavefront set. For every $t\in\mathbb R$ the joint kernel satisfies

$$
(t,x,y;\tau,\xi,-\eta)\in\mathrm{WF}(K)
\quad\Longrightarrow\quad
\tau=|\eta|_g=|\xi|_g>0\quad\text{and}\quad (x,\xi)=G^{-t}(y,\eta).
$$

Here $\tau$ is the time covector, $\xi\in T_x^*M$ and $\eta\in T_y^*M$.
The minus sign on the input covector belongs to the kernel convention.
The backward flow corresponds to the positive sign in the exponential.

## Depends on

- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Riemannian volume](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Schwartz kernel theorem](../../distributions/oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md)
- [Hörmander's wavefront set](../../distributions/wavefront-sets/hormander-wavefront-set.md)
- [Homogeneous canonical relations and Fourier integral operators](../fourier-integral-operators/canonical-relations-and-fourier-integral-operators.md), for the input sign convention
- [Hamilton vector fields on the cotangent bundle](../fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Geodesic flow on the unit tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md)

## Proof depends on

- [Fredholm property of elliptic operators](../elliptic-pseudodifferential-operators/fredholm-property-and-index-of-elliptic-psidos.md) and [global elliptic parametrices on compact manifolds](../elliptic-pseudodifferential-operators/smoothing-operators-and-global-elliptic-parametrix-on-compact-manifolds.md)
- [Spectral theorem for compact normal operators](../spectral-theory/compact-normal-hilbert-basis.md)
- [Weyl's eigenvalue counting law](sharp-weyl-eigenvalue-counting-law.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Wavefront set of an oscillatory integral](../../distributions/wavefront-sets/wavefront-set-of-oscillatory-integrals.md), for the diagonal delta distribution
- [Wavefront set of a distributional tensor product](../../distributions/wavefront-sets/wavefront-set-of-tensor-product.md)
- [Hörmander's theorem on propagation of singularities](../fourier-integral-operators/hormander-propagation-of-singularities.md)
- [Microlocal localization and sums of distributions](../../distributions/wavefront-sets/wavefront-set-projection-and-localization.md)
- [Compactness of the unit tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/the-unit-tangent-bundle/is-compact-unit-tangent-bundle.md)
- [Vector fields on compact manifolds are complete](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/maximal-mflow-domain-eq-univ-of-compact.md)

## Expansion

Separate the choice of time-frequency sign from propagation of the cosine
kernel with diagonal Cauchy data.

## Sources

The kernel bound is derived here. The references give context for the length
spectrum and the positive-time Poisson relation.

- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, arXiv:1504.02000v1][zelditch2015inverseV1], 8 April 2015, §1.2 (4) and §1.3 (5)–(6), p. 6 (not read; unverified).
- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, *Notices of the ICCM* 2(2) (2014), 1–20][zelditch2014inverse] (not read; unverified).

[zelditch2015inverseV1]: https://arxiv.org/abs/1504.02000v1
[zelditch2014inverse]: https://intlpress.com/site/pub/files/_fulltext/journals/iccm/2014/0002/0002/ICCM-2014-0002-0002-a001.pdf
