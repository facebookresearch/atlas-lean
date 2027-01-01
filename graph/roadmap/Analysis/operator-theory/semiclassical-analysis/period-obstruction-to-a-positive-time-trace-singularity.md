# Period obstruction to a positive-time trace singularity

Let $(M,g)$ be a compact smooth Riemannian manifold without boundary, of
dimension $n\ge 1$. Let $S$ be the [distributional half-wave trace](distributional-half-wave-trace.md)
of $e^{it\sqrt{-\Delta_g}}$, with eigenvalues counted with multiplicity,
including zero. The trace is a distribution in time, not a pointwise sum.

Write $G^t$ for the unit geodesic flow on the unit cotangent bundle $S^*M$,
using the metric to identify unit covectors with unit tangent vectors. Set

$$
\mathcal L(M,g)=\{t>0 : G^t(\rho)=\rho\text{ for some }\rho\in S^*M\}.
$$

These are the lengths of nonconstant closed geodesics, including all positive
iterates. Each length occurs only once in this set.

The positive-time Poisson relation is the inclusion

$$
\operatorname{sing\,supp} S\cap(0,\infty)\subseteq\mathcal L(M,g).
$$

Thus $S$ is smooth near each positive time that is not a period. The inclusion
asserts neither a singularity at every period nor a bound on its size. It
makes no assertion at time zero.

## Depends on

- [Distributional half-wave trace](distributional-half-wave-trace.md)
- [Geodesic flow on the unit tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md)
- [Singular support of a distribution](../../distributions/wavefront-sets/singular-support-of-a-distribution.md)

## Proof depends on

- [Half-wave kernel directions away from the zero section](half-wave-kernel-directions-away-from-the-zero-section.md)
- [Pullback of distributions and wavefront set bound](../../distributions/wavefront-sets/pullback-of-distributions-and-wavefront-set.md)
- [Hörmander topology on distributions with prescribed wavefront cone](../../distributions/wavefront-sets/hormander-topology-on-distributions-with-wavefront-bound.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)
- [Projection of the wavefront set onto singular support](../../distributions/wavefront-sets/wavefront-set-projection-and-localization.md)
- [Elliptic Sobolev regularity and a priori estimates](../elliptic-pseudodifferential-operators/global-elliptic-sobolev-regularity.md) in [Fourier Sobolev spaces](../../function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)
- [Weyl's eigenvalue counting law](sharp-weyl-eigenvalue-counting-law.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md) and [Fourier inversion](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Compactness of the unit tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/the-unit-tangent-bundle/is-compact-unit-tangent-bundle.md)
- [Continuity of the flow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/continuous-on-maximal-mflow.md)

## Expansion

Distinguish the identification of the integrated diagonal kernel with the
spectral trace after time testing from the fixed-covector condition for a
singular time.

## Sources

The inclusion is derived here. The references give context for the length
spectrum and the positive-time Poisson relation.

- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, arXiv:1504.02000v1][zelditch2015inverseV1], 8 April 2015, §1.2 (4) and §1.3 (5)–(6), p. 6 (not read; unverified).
- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, *Notices of the ICCM* 2(2) (2014), 1–20][zelditch2014inverse] (not read; unverified).

[zelditch2015inverseV1]: https://arxiv.org/abs/1504.02000v1
[zelditch2014inverse]: https://intlpress.com/site/pub/files/_fulltext/journals/iccm/2014/0002/0002/ICCM-2014-0002-0002-a001.pdf
