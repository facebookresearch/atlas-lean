# Polar angle on a slit annulus

In the plane remove the positive horizontal radius from the open annulus between radii one and two:

$$
\Omega=\{x\in\mathbb R^2:1<|x|<2\}\setminus\{(a,0):1<a<2\}.
$$

For $x\in\Omega$, let $u(x)$ be the unique angle $\theta\in(0,2\pi)$ with $x=|x|(\cos\theta,\sin\theta)$. This bounded function belongs to $W^{1,\infty}(\Omega)$. It is Lipschitz on a neighborhood of each point of $\Omega$, but has no global Lipschitz bound in the Euclidean distance. In fact there is no estimate $|u(x)-u(y)|\le C|x-y|^\alpha$ on all of $\Omega$ for $0<\alpha\le1$ and finite $C$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): take order one, with smooth test functions compactly supported inside the slit annulus. No derivative across the removed radius is being taken.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md): for $z=x_1+ix_2$ in the slit annulus use $u(z)=\pi+\operatorname{Im}\operatorname{Log}(-z)$, not the principal argument of $z$. Thus $\nabla u=(-x_2,x_1)/|z|^2$, bounded on the annulus; integrating on a small ball contained in the domain gives local Lipschitz continuity. At radius $3/2$ the angles $h$ and $2\pi-h$ have values tending to opposite ends of the branch while their Euclidean distance tends to zero, ruling out every stated global Hölder bound.
- [Integration by parts on `ℝⁿ`](../../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): for each compactly supported test in the domain, localize the smooth branch by a smooth cutoff equal to one near the test support before extending by zero. The classical partials therefore represent the weak partials on the domain; both they and $u$ are bounded.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.4, Example 3.33, p. 81](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=84), with the Hölder convention in [§3.3, p. 75](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=78). For the classical-to-weak derivative step see §1.1, Definition 1.2 and Remarks 1.3(1), pp. 2–3.
