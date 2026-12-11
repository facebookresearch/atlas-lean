# Poincaré estimate using the gradient on the same cube

Let $n\ge1$, $1\le p<\infty$, and let $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$ be real-valued on an open set $\Omega\subseteq\mathbb R^n$. Here $W^{1,p}_{\mathrm{loc}}(\Omega)$ requires $u$ and its first weak derivatives to be in $L^p$ on each open set compactly contained in $\Omega$; $Du$ is the weak gradient.

For $x\in\mathbb R^n$ and $\ell>0$ write $Q=x+[-\ell/2,\ell/2]^n$. For a cube $E$, let $h_E=|E|^{-1}\int_E h(y)\,dy$, with $|E|$ its Lebesgue volume. There is a constant $C(n,p)$ such that for every $Q$ compactly contained in $\Omega$,

$$
\left(\frac{1}{|Q|}\int_Q |u-u_Q|^p\,dy\right)^{1/p}
\le C(n,p)\,\ell\left(\frac{1}{|Q|}\int_Q |Du|^p\,dy\right)^{1/p}.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/hadwiger-covering-and-illumination-problem/coordinate-cube.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Local smooth approximation of Sobolev functions by mollification](../../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Expansion

Attach the coordinate-segment estimate on a cube and the almost-everywhere subsequence used in the approximation step of Kinnunen’s Theorem 3.12, pp. 70–71.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Theorem 3.12 and proof, pp. 70–71](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=73) (both averages on the same cube).
- Kinnunen, [§3.2, pp. 69–70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=72) (closed coordinate cubes, side length and normalized averages); [§1.2, Definition 1.8 and the local-space convention, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).

## Related topics

- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)
