# Critical mean oscillation on a cube from its doubled gradient average

Let $n\ge 2$, $1\le p < n$, and $q=np/(n-p)$. Let $\Omega\subseteq\mathbb R^n$ be open and $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$ real-valued. This means that $u$ and its weak gradient $Du$ belong to $L^p$ on every open set compactly contained in $\Omega$.

For $x\in\mathbb R^n$ and $\ell>0$, set $Q=x+[-\ell/2,\ell/2]^n$ and $2Q=x+[-\ell,\ell]^n$. Write $|E|$ for Lebesgue volume and $u_Q=|Q|^{-1}\int_Q u(y)\,dy$. If $2Q$ is compactly contained in $\Omega$, then

$$
\left(\frac{1}{|Q|}\int_Q |u-u_Q|^q\,dy\right)^{1/q}
\le C(n,p)\,\ell\left(\frac{1}{|2Q|}\int_{2Q}|Du|^p\,dy\right)^{1/p}.
$$

The constant depends only on $n$ and $p$. The endpoint $p=1$ gives $q=n/(n-1)$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md)
- [Sobolev class $W^{k,p}(U)$](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): take $k=1$ on each open set compactly contained in $\Omega$.

## Proof depends on

- [Weak cutoff extension with scale control on nested cubes](weak-cutoff-extension-with-scale-control-on-nested-cubes.md): the extension agrees with $u-u_{2Q}$ on $Q$ almost everywhere, where $u_{2Q}$ is the average on $2Q$.
- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md): use the whole-space estimate for weak gradients.
- [Hölder's inequality for functions with values in $[0,\infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): control the average of the extension on $Q$.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)

## Sources

The estimate is derived here. For the doubled-cube estimate and the whole-space inequality, respectively:

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Theorem 3.13, pp. 71–72](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=74) (not read; unverified) and [§3.1, Theorem 3.3, p. 62](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=65) (not read; unverified).
- For the cube and average conventions, Kinnunen, [§3.2, pp. 69–70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=72) (not read; unverified). For the local Sobolev class, [§1.2, Definition 1.8 and the local-space convention, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7) (not read; unverified).
