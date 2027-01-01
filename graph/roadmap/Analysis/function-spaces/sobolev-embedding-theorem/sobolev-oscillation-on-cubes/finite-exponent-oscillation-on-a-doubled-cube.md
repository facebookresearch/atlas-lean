# Finite-exponent oscillation estimates on a doubled cube

Let $n\ge2$, $1<p<\infty$, and $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$ be real-valued on an open set $\Omega\subseteq\mathbb R^n$. Here $W^{1,p}_{\mathrm{loc}}(\Omega)$ requires $u$ and its first weak derivatives to be in $L^p$ on each open set compactly contained in $\Omega$; $Du$ is the weak gradient. Take $1\le q\le np/(n-p)$ if $p<n$, or any $1\le q<\infty$ if $p\ge n$.

For $x\in\mathbb R^n$ and $\ell>0$ write $Q=x+[-\ell/2,\ell/2]^n$. For a cube $E$, let $h_E=|E|^{-1}\int_E h(y)\,dy$, with $|E|$ its Lebesgue volume. Write $2Q=x+[-\ell,\ell]^n$ for the concentric cube of side $2\ell$. There exists $C(n,p,q)$ such that whenever $2Q$ is compactly contained in $\Omega$,

$$
\left(\frac{1}{|Q|}\int_Q |u-u_Q|^q\,dy\right)^{1/q}
\le C(n,p,q)\,\ell\left(\frac{1}{|2Q|}\int_{2Q}|Du|^p\,dy\right)^{1/p}.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): apply the order-one definition on each open set compactly contained in $\Omega$.

## Proof depends on

- [Critical mean oscillation on a cube from its doubled gradient average](critical-mean-oscillation-on-a-cube-from-its-doubled-gradient-average.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Theorem 3.17, (3.18) and proof using (3.19), p. 74](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=77) (the range $n\ge2$ for the proof by choosing a subcritical exponent).
- Kinnunen, [§3.2, pp. 69–70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=72) (closed coordinate cubes, side length and normalized averages); [§1.2, Definition 1.8 and the local-space convention, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
