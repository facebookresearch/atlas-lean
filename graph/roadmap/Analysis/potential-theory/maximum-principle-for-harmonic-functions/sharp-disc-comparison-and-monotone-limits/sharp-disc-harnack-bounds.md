# Optimal two-sided Harnack bounds on concentric discs

Let $u$ be a nonnegative real harmonic function on the open disc $|z-p|<R$, with $R>0$. For $0<r<R$ and $|z-p|\le r$,

$$\frac{R-r}{R+r}\,u(p)\;\le\;u(z)\;\le\;\frac{R+r}{R-r}\,u(p).$$

The constants are optimal. In the unit disc centered at zero, the positive harmonic function $u(z)=\operatorname{Re}((1+z)/(1-z))$ has $u(0)=1$ and attains the upper and lower bounds at $z=r$ and $z=-r$, respectively. No boundary values on $|z-p|=R$ are required.

## Depends on

- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Open unit disc](../../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md): a general open disc is $p+R\mathbb D$.

## Proof depends on

- [Dirichlet problem on a disc](../../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): apply on an intermediate circle of radius $S$ with $r<S<R$, where boundary values are available.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../eq-on-closure-of-neg-laplacian-eq.md): uniqueness identifies the Poisson extension with $u$ on the smaller disc.
- [Poisson Extension eq poisson Integral of mem ball](../../poisson-integral-formula-on-a-disc/poisson-extension-eq-poisson-integral-of.md): the integral kernel on the intermediate disc bounds $u(z)$ by a multiple of the mean at the center.

## Expansion

Attach the explicit two-sided Poisson-kernel estimate on the intermediate circle and the limit $S\uparrow R$ in Theorem 7.2.7, p. 180.

## Related topics

- [Harnack's inequality for harmonic functions](../harnack-inequality.md): this gives a comparison with an unspecified constant on relatively compact connected open sets, not the two optimal planar disc factors.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.2.3, Theorem 7.2.7 and its proof on pp. 179–180, with the equality examples following the proof on p. 180.
