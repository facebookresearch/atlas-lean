# Positive-time Poisson relation for the half-wave trace

Let $(M,g)$ be a compact smooth Riemannian manifold without boundary, of dimension $n\ge 1$. Write $S$ for the distributional trace of $e^{it\sqrt{-\Delta_g}}$. Let $\mathcal L(M,g)$ be the set of lengths of nonconstant closed geodesics, including their iterates and counting each length only once. Equivalently, these are the positive periods of the unit geodesic flow, not just the least periods.

Then

$$
\operatorname{sing\,supp} S\cap(0,\infty)\subseteq\mathcal L(M,g).
$$

Thus the trace is smooth near every positive time that is not a period. The inclusion does not assert a singularity at every period.

## Depends on

- [Distributional half-wave trace](distributional-half-wave-trace.md)
- [Geodesic flow on the unit tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md)
- [Singular support of a distribution](../../distributions/wavefront-sets/singular-support-of-a-distribution.md)

## Proof depends on

- [Homogeneous canonical relations and Fourier integral operators](../fourier-integral-operators/canonical-relations-and-fourier-integral-operators.md): describe the half-wave kernel by the geodesic canonical relation.
- [Pullback of distributions and wavefront set bound](../../distributions/wavefront-sets/pullback-of-distributions-and-wavefront-set.md): restrict the spatial variables to the diagonal in local coordinates.
- [Pushforward and Schwartz kernel wavefront calculus](../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md): integrate over the spatial variable to obtain a distribution in time.
- [Projection, conic closedness, and microlocal localization of wavefront sets](../../distributions/wavefront-sets/wavefront-set-projection-and-localization.md): project the wavefront bound to singular support.

## Expansion

Establish the wavefront bound for the half-wave kernel at nonzero times. Justify restriction to the spatial diagonal and the identification of its spatial integral with the spectral trace. Pass from the local wavefront bounds to the global fixed-point condition on the unit geodesic flow.

## Sources

- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, arXiv:1504.02000v1][zelditch2015inverseV1], 8 April 2015, §1.2 (4) and §1.3 (5)–(6), p. 6, for the length spectrum and the Poisson relation, here stated at positive times.
- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, *Notices of the ICCM* 2(2) (2014), 1–20][zelditch2014inverse] (not read; unverified).

[zelditch2015inverseV1]: https://arxiv.org/abs/1504.02000v1
[zelditch2014inverse]: https://intlpress.com/site/pub/files/_fulltext/journals/iccm/2014/0002/0002/ICCM-2014-0002-0002-a001.pdf
