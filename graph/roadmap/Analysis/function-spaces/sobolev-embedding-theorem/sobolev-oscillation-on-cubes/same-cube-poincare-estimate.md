# Poincaré estimate using the gradient on the same cube

Let $n\ge1$, $1\le p<\infty$, and let $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$ be real-valued on an open set $\Omega\subseteq\mathbb R^n$. Here $W^{1,p}_{\mathrm{loc}}(\Omega)$ requires $u$ and its first weak derivatives to be in $L^p$ on each open set compactly contained in $\Omega$; $Du$ is the weak gradient.

For $x\in\mathbb R^n$ and $\ell>0$ write $Q=x+[-\ell/2,\ell/2]^n$. For a cube $E$, let $h_E=|E|^{-1}\int_E h(y)\,dy$, with $|E|$ its Lebesgue volume. There is a constant $C(n,p)$ such that for every $Q$ compactly contained in $\Omega$,

$$
\left(\frac{1}{|Q|}\int_Q |u-u_Q|^p\,dy\right)^{1/p}
\le C(n,p)\,\ell\left(\frac{1}{|Q|}\int_Q |Du|^p\,dy\right)^{1/p}.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): apply the order-one definition on each open set compactly contained in $\Omega$.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Local smooth approximation of Sobolev functions by mollification](../../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md): on the cube apply this to $|u_i-u|^p$ with threshold $\varepsilon^p$ to get convergence in measure.
- [Convergence in probability via subsequential a.s. convergence](../../../../Probability/convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md): with Lebesgue measure restricted to the cube, take the identity subsequence to obtain a subsequence converging almost everywhere.

## Expansion

For smooth $u$, write $Q=\prod_{j=1}^n[a_j,b_j]$, so that $b_j-a_j=\ell$, and join $y,z\in Q$ by replacing the coordinates of $y$ by those of $z$, one at a time. The fundamental theorem of calculus, Hölder's inequality on each coordinate interval, and the power bound for a sum of $n$ nonnegative terms give

$$
|u(z)-u(y)|^p\le n^p\ell^{p-1}\sum_{j=1}^n\int_{a_j}^{b_j}|Du(z_1,\ldots,z_{j-1},t,y_{j+1},\ldots,y_n)|^p\,dt.
$$

Hölder's inequality for the normalized average in $y$ bounds $|u(z)-u_Q|^p$ by the average of $|u(z)-u(y)|^p$. Integrate in $z$ and apply Fubini: in each summand the $n$ used coordinates give the integral of $|Du|^p$ over $Q$, and the $n+1$ unused coordinates give $\ell^{n+1}$. Dividing this factor by $|Q|=\ell^n$ leaves $\ell$. The unnormalized inequality is therefore $\int_Q|u-u_Q|^p\le n^{p+1}\ell^p\int_Q|Du|^p$.

For general $u$, take smooth approximants converging in $W^{1,p}$ on the interior of $Q$. Their cube averages converge by Hölder's inequality, and a subsequence converges almost everywhere on $Q$. Fatou's lemma on the oscillation side and convergence in $L^p$ on the gradient side pass the estimate to $u$ (Theorem 3.12, pp. 70–71).

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Theorem 3.12 and proof, pp. 70–71](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=73) (both averages on the same cube).
- Kinnunen, [§3.2, pp. 69–70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=72) (closed coordinate cubes, side length and normalized averages); [§1.2, Definition 1.8 and the local-space convention, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).

## Related topics

- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)
