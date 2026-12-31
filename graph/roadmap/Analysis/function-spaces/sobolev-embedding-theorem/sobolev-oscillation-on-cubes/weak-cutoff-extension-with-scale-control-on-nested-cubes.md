# Weak cutoff extension with scale control on nested cubes

Let $n\ge 2$, $1\le p < n$, and let $\Omega\subseteq\mathbb R^n$ be open. Suppose $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$ is real-valued: $u$ and its weak gradient $Du$ belong to $L^p$ on every open set compactly contained in $\Omega$.

For $x\in\mathbb R^n$ and $\ell>0$, let $Q=x+[-\ell/2,\ell/2]^n$ and $2Q=x+[-\ell,\ell]^n$. Assume $2Q$ is compactly contained in $\Omega$. Write $u_{2Q}=|2Q|^{-1}\int_{2Q}u(y)\,dy$ for the average on $2Q$, where $|2Q|$ is its Lebesgue volume.

There is a real-valued function $w\in W^{1,p}(\mathbb R^n)$ with a representative supported in a compact subset of the interior of $2Q$ such that

$$
w=u-u_{2Q}\quad\text{almost everywhere on }Q,\qquad
\|Dw\|_{L^p(\mathbb R^n)}\le C(n,p)\,\|Du\|_{L^p(2Q)}.
$$

These norms use Lebesgue integrals, not averages. The constant depends only on $n$ and $p$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md)
- [Sobolev class $W^{k,p}(U)$](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): take $k=1$ on each open set compactly contained in $\Omega$.
- [Sobolev space $W^{k,p}(\mathbb R^n)$](../mem-sobolev-wk.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): a cutoff equal to one on $[-1/2,1/2]^n$ with support in $(-1,1)^n$ gives a gradient bound $C(n)/\ell$ after rescaling.
- [Sobolev localization by a smooth cutoff](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/sobolev-cutoff-localization.md): use the rescaled cutoff on the interior of $2Q$ with data $u-u_{2Q}$ and inner open set $\operatorname{int} Q$.
- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): bound each product using the cutoff or its gradient.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Poincaré estimate using the gradient on the same cube](same-cube-poincare-estimate.md): apply it on $2Q$, of side $2\ell$.

## Sources

The extension estimate is derived here. For the cutoff argument and the weak product rule, respectively:

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Theorem 3.13, pp. 71–72](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=74) (not read; unverified) and [§1.3, Lemma 1.14(5), p. 9](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12) (not read; unverified).
- For the cube and average conventions, Kinnunen, [§3.2, pp. 69–70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=72) (not read; unverified). For the local Sobolev class, [§1.2, Definition 1.8 and the local-space convention, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7) (not read; unverified).
