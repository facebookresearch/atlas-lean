# Fourier integral of area measure on a two-sphere

On the sphere $S_R=\{x\in\mathbb R^3:|x|=R\}$ of radius $R>0$, let $d\sigma$ denote ordinary surface area. For a nonzero frequency $\xi\in\mathbb R^3$, the positive-phase integral is

$$
\int_{S_R}e^{i x\cdot\xi}\,d\sigma(x)=4\pi R\,\frac{\sin(R|\xi|)}{|\xi|}.
$$

## Depends on

- [Euclidean three-space](../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Dot product on $\mathbb{R}^3$](../../../Biology/bioinformatics/rna-secondary-structure/rna-branching-polytope-and-parametric-folding/dot.md)
- [Unit Sphere](../sphere-restriction-exponent/unit-sphere.md): $S_R$ is the sphere of radius $R$ about the same centre.
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): here the boundary is that of the ball of radius $R$.

## Proof depends on

- [Unsigned area on one patch and across charts](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/unsigned-area.md): take an orthonormal frame with polar axis $\xi/|\xi|$. The sphere chart $R(\sin\phi\cos\theta,\sin\phi\sin\theta,\cos\phi)$ has perpendicular coordinate velocities of lengths $R$ and $R\sin\phi$, so its area density is $R^2\sin\phi$. The poles and the meridian omitted by the open chart have zero surface area. In this frame $x\cdot\xi=R|\xi|\cos\phi$.
- [Band integral of a complex exponential is a sinc kernel](../../control-theory/transfer-functions-and-feedback/sampled-data-systems/band-limited-signals-and-sampling/integral-cexp-band-eq-sinc.md): the azimuth gives $2\pi$; with $u=\cos\phi$ the remaining integral is $R^2\int_{-1}^1 e^{iR|\xi|u}\,du$. In the linked convention take $T=1/2$ and $s=R|\xi|/(2\pi)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=291), APM346, snapshot of 7 June 2021, §9.1.1, plane-wave calculation after (9.1.5), printed pp. 281–282; the unnumbered integral on p. 282 has radius $ct$ and frequency length $\omega$.

## Related topics

- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)
