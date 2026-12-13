# The first finite-radius correction to the plane Radon profile of a three-dimensional wave

Let $u_{tt}=\Delta u$ on $\mathbb R^3$, with zero initial displacement and real initial velocity $g\in C_c^2(\mathbb R^3)$ supported in $|y|\le A$, $A>0$. For a unit direction $\omega$ and plane offset $p$, put

$$
 H(\omega,p)=\int_{\omega^\perp}g(v+p\omega)\,dv,\qquad
 J(\omega,p)=\int_{\omega^\perp}|v+p\omega|^2g(v+p\omega)\,dv.
$$

These are the ordinary plane Radon transforms of $g$ and of $y\mapsto |y|^2g(y)$. Define $B(\omega,p)=(\partial_p J(\omega,p)-p^2\partial_p H(\omega,p))/2$. For each $S\ge0$ there is a finite constant $C(A,S)$ such that whenever $R\ge2(1+A+S)$,

$$
 \sup_{|\omega|=1,\,|s|\le S}\left|4\pi R\,u(R+s,R\omega)-H(\omega,-s)-\frac{B(\omega,-s)}{R}\right|
 \le \frac{C(A,S)\,\|g\|_{C^2}}{R^2}.
$$

Here time is the first argument of $u$ and the norm controls the supremum of the function and its first two derivatives. Thus the leading plane is at **minus** the time offset. The order $1/R$ correction to the leading profile cannot in general be omitted, even when that leading profile vanishes at the selected plane.

## Depends on

- [Euclidean Radon transform](euclidean-radon-transform.md): $dv$ is ordinary Euclidean area on $\omega^\perp$, transported to the parallel plane. Thus $p$ is signed distance. The two offset derivatives can be taken under the integrals: locally in $p$, the integrands and their first derivatives are bounded and vanish for $|v|>A$.
- [Spherical mean](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md): the spherical mean uses area divided by $4\pi t^2$ on a sphere of radius $t$. The estimate concerns the rescaled displacement itself, not its time derivative.

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/kirchhoff-formula.md): put $t=R+s>0$. For these data $u(t,R\omega)=(4\pi t)^{-1}\int_{|y-R\omega|=t}g(y)\,d\sigma(y)$. Write $y=v+z\omega$, where $v\perp\omega$ and $r=|v|$. Only $r\le A$ contributes, and $t>A$. The root $z=R+\sqrt{t^2-r^2}$ lies beyond the support. On the other sheet $z=R-\sqrt{t^2-r^2}$, and its area element is $t\,dv/\sqrt{t^2-r^2}$: the height gradient is $v/\sqrt{t^2-r^2}$, so the graph area factor is $\sqrt{1+|v|^2/(t^2-r^2)}$. With $h=1/R$ and $D=((1+sh)^2-r^2h^2)^{1/2}$, rationalization gives $z=-s+hr^2/(1+sh+D)$. Consequently $4\pi R u$ is exactly the integral of $D^{-1}g(v+z\omega)$ over the disk $r\le A$.
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md): expand this last integrand in $h$ at zero. There $D=1$, $\partial_h D=s$, $z=-s$ and $\partial_h z=r^2/2$. The linear coefficient is $-s g(v-s\omega)+(r^2/2)\partial_\omega g(v-s\omega)$, where $\partial_\omega g=\nabla g\cdot\omega$. To bound the remainder, on the compact parameter box $|s|\le S$, $0\le r\le A$, $0\le h\le 1/[2(1+A+S)]$ both factors $1+(s\pm r)h$ in $D^2$ are at least $1/2$. Thus $D^{-1}$ and $z$, with their first two $h$ derivatives, are uniformly bounded by constants depending only on $A,S$ on the entire box. The chain and product rules bound the second derivative of the integrand by a constant times $\|g\|_{C^2}$ independently of $v,\omega$. Taylor’s remainder integrated over area $\pi A^2$ gives the asserted uniform bound. For the coefficient set $p=-s$: differentiating $J$ contributes $2pH+\int(r^2+p^2)\partial_\omega g(v+p\omega)\,dv$. Subtracting $p^2\partial_p H$ and halving therefore gives exactly the integrated linear coefficient. Finally fix a direction $e$ and take $g(y)=(e\cdot y)\psi(|y|^2)$ with smooth nonnegative compactly supported $\psi$ positive near zero. At $\omega=e,p=0$ the leading transform vanishes, whereas $B(e,0)=\tfrac12\int_{e^\perp}|v|^2\psi(|v|^2)\,dv>0$. The estimate then gives a nonzero limit for $R$ times the discrepancy from the leading profile.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=291), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.1, (9.1.1)–(9.1.4), printed p. 281, for the three-dimensional Cauchy problem and its sphere integral with initial velocity only, specialized to wave speed one. The weighted plane-transform correction, its uniform remainder and the example showing the correction is necessary are deductions here.
