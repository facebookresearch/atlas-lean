# Critical-exponent oscillation estimate on a doubled cube

Let $1\le p<n$ and set $p^*=np/(n-p)$. Suppose $u$ is real-valued and belongs to $W^{1,p}_{\mathrm{loc}}(\Omega)$ for an open set $\Omega\subseteq\mathbb R^n$. Here $W^{1,p}_{\mathrm{loc}}(\Omega)$ requires $u$ and its first weak derivatives to be in $L^p$ on each open set compactly contained in $\Omega$; $Du$ is the weak gradient.

For $x\in\mathbb R^n$ and $\ell>0$ write $Q=x+[-\ell/2,\ell/2]^n$. For a cube $E$, let $h_E=|E|^{-1}\int_E h(y)\,dy$, with $|E|$ its Lebesgue volume. Write $2Q=x+[-\ell,\ell]^n$ for the concentric cube of side $2\ell$. If $2Q$ is compactly contained in $\Omega$, then

$$
\left(\frac{1}{|Q|}\int_Q |u-u_Q|^{p^*}\,dy\right)^{1/p^*}
\le C(n,p)\,\ell\left(\frac{1}{|2Q|}\int_{2Q}|Du|^p\,dy\right)^{1/p}.
$$

The constant depends only on $n$ and $p$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): apply the order-one definition on each open set compactly contained in $\Omega$.

## Proof depends on

- [Poincaré estimate using the gradient on the same cube](same-cube-poincare-estimate.md)
- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): take the value one on the closed unit cube with support inside its open double. A fixed smooth cutoff there has bounded gradient; translation and dilation to side length $\ell$ give the bound $C(n)/\ell$.

## Expansion

Attach the weak Leibniz rule for the smooth cutoff and the zero extension of the localized product to $W^{1,p}(\mathbb R^n)$ used in Theorem 3.13 (pp. 71–72; Lemma 1.14(5), p. 9).

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Theorem 3.13, pp. 71–72](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=74) (estimate and cutoff argument); [§3.1, Theorem 3.3, p. 62](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=65) and [§1.3, Lemma 1.14(5), p. 9](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12) (whole-space inequality and weak product rule).
- Kinnunen, [§3.2, pp. 69–70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=72) (closed coordinate cubes, side length and normalized averages); [§1.2, Definition 1.8 and the local-space convention, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
