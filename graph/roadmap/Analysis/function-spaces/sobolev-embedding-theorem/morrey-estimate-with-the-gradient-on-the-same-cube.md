# Morrey estimate with the gradient on the same cube

Let $\Omega\subseteq\mathbb R^n$ be open, $n\ge1$, and $n<p<\infty$. A real $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$ and its first weak partial derivatives are $p$-integrable on every relatively compact open subset of $\Omega$. There is a continuous representative $v$ of $u$ such that, for every closed axis-parallel cube $Q=a+[-\ell/2,\ell/2]^n$ of side $\ell>0$ compactly contained in $\Omega$ and all $y,z\in Q$,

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

## Proof depends on

- [Hadamard's lemma](../../real-functions/multivariable-calculus/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md): for smooth $u$, fix $y\in Q$ and average the segment identity $u(w)-u(y)=\int_0^1\nabla u(y+t(w-y))\cdot(w-y)\,dt$ over $w\in Q$. The segment stays in $Q$, and $|w-y|\le\sqrt n\,\ell$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $0<t\le1$, the affine image $Q_t=y+t(Q-y)$ lies in $Q$ and has volume $t^n|Q|$. Changing variables and applying Hölder bounds the average of $|\nabla u(y+t(w-y))|$ by $(t^n|Q|)^{-1/p}\|\nabla u\|_{L^p(Q)}$. Since $\int_0^1 t^{-n/p}\,dt=p/(p-n)$ is finite, the deviation from the cube mean is at most $C(n,p)\ell^{1-n/p}\|\nabla u\|_{L^p(Q)}$.
- [Spatial mean](../sobolev-classes-on-space-time-cylinders/spatial-mean.md): for distinct $y,z$, set $s=\max_j|z_j-y_j|$. Inside each coordinate interval of $Q$ choose a closed subinterval of length $s$ containing both coordinates; their product is a subcube $P\subseteq Q$. Subtract its mean at both points and apply the preceding estimate on $P$. Now $s\le |z-y|$ and $\|\nabla u\|_{L^p(P)}\le\|\nabla u\|_{L^p(Q)}$. For $z=y$ the inequality is immediate.
- [Local smooth approximation of Sobolev functions by mollification](../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): mollify locally near $Q$ and apply the cube-mean bound to differences of the smooth approximants. Their gradient differences tend to zero in $L^p(Q)$ and their means are Cauchy by $L^p(Q)$ convergence. Thus they converge uniformly on the closed cube to a continuous version of $u$, and the estimate passes to every pair there. Local versions agree on overlapping interiors because they are continuous and equal almost everywhere. Since $Q$ lies inside $\Omega$, limits from its interior give the same values on its faces.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.3, estimate (3.24) and its segment-averaging proof, p. 76](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=79); [Remarks 3.25(1), (3), continuous representative and local form, p. 77](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=80).

## Related topics

- [Sobolev embedding theorem (Morrey regime)](sobolev-embedding.md)
