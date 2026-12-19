# Optimal two-sided Harnack bounds on concentric discs

Let $u$ be a nonnegative real harmonic function on the open disc $|z-p|<R$, with $R>0$. For $0<r<R$ and $|z-p|\le r$,

$$\frac{R-r}{R+r}\,u(p)\;\le\;u(z)\;\le\;\frac{R+r}{R-r}\,u(p).$$

The constants are optimal. In the unit disc centered at zero, the positive harmonic function $u(z)=\operatorname{Re}((1+z)/(1-z))$ has $u(0)=1$ and attains the upper and lower bounds at $z=r$ and $z=-r$, respectively. No boundary values on $|z-p|=R$ are required.

## Depends on

- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Open unit disc](../../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md): a general open disc is $p+R\mathbb D$.

## Proof depends on

- [Dirichlet problem on a disc](../../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): apply on an intermediate circle of radius $S$ with $r<S<R$, where boundary values are available.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../eq-on-closure-of-neg-laplacian-eq.md): uniqueness identifies the Poisson extension with $u$ on the smaller disc.
- [Poisson Extension eq poisson Integral of mem ball](../../poisson-integral-formula-on-a-disc/poisson-extension-eq-poisson-integral-of.md): the integral kernel on the intermediate disc bounds $u(z)$ by a multiple of the mean at the center.
- [Poisson Integral](../../poisson-integral-formula-on-a-disc/poisson-integral.md) and [Poisson Kernel eq of mem sphere](../../poisson-integral-formula-on-a-disc/poisson-kernel-eq-of-mem-sphere.md): on the circle of radius $S$, the kernel at $z$ is $(S^2-|z-p|^2)/|\zeta-z|^2$. The triangle bounds $S-|z-p|\le |\zeta-z|\le S+|z-p|$ give both comparison factors.
- [Mean-value property of harmonic functions, and its converse](../harmonic-on-nhd-iff-forall-average-close.md): use its forward planar circle-average statement for the mean of the boundary data at $p$.

## Related topics

- [Harnack's inequality for harmonic functions](../harnack-inequality.md): this gives a comparison with an unspecified constant on relatively compact connected open sets, not the two optimal planar disc factors.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.2.3, Theorem 7.2.7 and its proof on pp. 179–180, with the equality examples following the proof on p. 180.
- Pinned Mathlib gives the [upper kernel bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Poisson.lean#L101 "re_herglotzRieszKernel_le") and [lower kernel bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Poisson.lean#L134 "le_re_herglotzRieszKernel"); the [real part of the Herglotz–Riesz kernel is the Poisson kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Poisson.lean#L73 "poissonKernel_eq_re_herglotzRieszKernel"). The [real part of an analytic function is harmonic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Harmonic/Constructions.lean#L55 "AnalyticAt.harmonicAt_re"), as used for the extremizer.
