# Morrey estimate with the gradient on the same cube

Let $\Omega\subseteq\mathbb R^n$ be open, $n\ge1$, and $n<p<\infty$. A real $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$ and its first weak partial derivatives are $p$-integrable on every relatively compact open subset of $\Omega$. There is a constant $C(n,p)$ depending only on $n,p$ and a continuous function $v:\Omega\to\mathbb R$, equal to $u$ Lebesgue-almost everywhere, such that, for every closed axis-parallel cube $Q=a+[-\ell/2,\ell/2]^n$ of side $\ell>0$ compactly contained in $\Omega$ and all $y,z\in Q$,

$$
|v(z)-v(y)|\le C(n,p)\,|z-y|^{1-n/p}
\left(\int_Q |\nabla u(w)|^p\,dw\right)^{1/p}.
$$

Here $|z-y|$ and $|\nabla u|$ are Euclidean lengths, and the integral is with respect to Lebesgue measure. The same representative works on all the cubes. Only the gradient on $Q$ enters, even for points on its boundary.

## Depends on

- [Euclidean space $\mathbb{R}^n$](e.md)
- [Closed cubes in Euclidean space](../../harmonic-analysis/fourier-transform/fractal-uncertainty-principle/cube.md)
- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md) and [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the representative is continuous on the open set and agrees with the original class almost everywhere there.
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the integral of the weak gradient is with respect to $n$-dimensional Lebesgue measure, without division by $|Q|$.

## Proof depends on

- [Hadamard's lemma](../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md): for $u$ smooth on an open neighborhood of $Q$, use a slightly larger open convex cube in that neighborhood and fix $y\in Q$ and average the segment identity $u(w)-u(y)=\int_0^1\nabla u(y+t(w-y))\cdot(w-y)\,dt$ over $w\in Q$. The segment stays in $Q$, and $|w-y|\le\sqrt n\,\ell$.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): after taking the absolute value in the segment estimate, interchange the integral over the cube with the integral over the segment parameter.
- [Lebesgue measure under an invertible affine map](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): for $0<t\le1$, the map $w\mapsto y+t(w-y)$ has Jacobian determinant $t^n$ and sends $Q$ into $Q$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $0<t\le1$, the affine image $Q_t=y+t(Q-y)$ lies in $Q$ and has volume $t^n|Q|$. Changing variables and applying Hölder bounds the average of $|\nabla u(y+t(w-y))|$ by $(t^n|Q|)^{-1/p}\|\nabla u\|_{L^p(Q)}$. Since $\int_0^1 t^{-n/p}\,dt=p/(p-n)$ is finite, the deviation from the cube mean is at most $C(n,p)\ell^{1-n/p}\|\nabla u\|_{L^p(Q)}$.
- [Spatial mean](../sobolev-classes-on-space-time-cylinders/spatial-mean.md): the two deviations from a common cube mean bound the difference of the point values in (3.24); apply this on a subcube of side $\|z-y\|_\infty$ containing the pair.
- [Local smooth approximation of Sobolev functions by mollification](../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): localize to a slightly larger relatively compact open neighborhood of $Q$; smooth approximants converge with their gradients in $L^p$ on a neighborhood of the cube, hence the gradient norms on $Q$ converge.
- [Almost every point is a Lebesgue point, for doubling measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-almost-everywhere/ae-tendsto-average-norm-sub.md) and [Standard Friedrichs mollifier on Euclidean space](../sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): the mollification error at a Lebesgue point is bounded by a fixed multiple of the mean of $|u-u(x)|$ on the shrinking ball. Pass to the limit at both points in this full-measure set.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): the two-point estimate gives Cauchy values along good points approaching any point of a closed cube. Their limits are independent of the sequence, and the extensions agree on overlapping interiors. Interior good points also approximate every point on a face.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.3, estimate (3.24) and its segment-averaging proof, p. 76](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=79); [Remarks 3.25(1), (3), continuous representative and local form, p. 77](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=80). Equation (3.24) is the smooth estimate in terms of cube side length. Remark 3.25(3) states the local point-separation estimate. The proof of Theorem 3.23 uses [Lemma 1.18(2), p. 14](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=17) and [Theorem 1.19, p. 17](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=20); Remark 3.25(1) describes extension from the full-measure set.

## Related topics

- [Sobolev embedding theorem (Morrey regime)](sobolev-embedding.md)
