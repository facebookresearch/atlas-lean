# Poincaré estimate with a positive-volume zero set

Let $n\ge1$, $1<p<\infty$, and $u\in W^{1,p}(\mathbb R^n)$ be real-valued, with weak gradient $Du$. Let $Q=x+[-\ell/2,\ell/2]^n$ for $x\in\mathbb R^n$ and $\ell>0$. Suppose $u$ vanishes on a measurable subset $A\subseteq Q$ of Lebesgue volume $|A|\ge\gamma|Q|$, where $0<\gamma\le1$.

With a constant $C(n,p)$ independent of $\gamma$, one has

$$
\bigl[1-(1-\gamma)^{1-1/p}\bigr]
\left(\frac1{|Q|}\int_Q |u|^p\,dy\right)^{1/p}
\le C(n,p)\,\ell\left(\frac1{|Q|}\int_Q |Du|^p\,dy\right)^{1/p}.
$$

Thus the same estimate without the bracket holds with a constant depending on $n,p,\gamma$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../mem-sobolev-wk.md)
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)

## Proof depends on

- [Poincaré estimate using the gradient on the same cube](same-cube-poincare-estimate.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Remark 3.20, pp. 74–75](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=77) (mean bound, absorption factor, and estimate with no subtracted mean); [Theorem 3.12, p. 70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=73) (same-cube Poincaré input).
- Kinnunen, [§3.2, pp. 69–70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=72) (closed coordinate cubes, side length and normalized averages); [§1.2, Definition 1.8 and the local-space convention, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
