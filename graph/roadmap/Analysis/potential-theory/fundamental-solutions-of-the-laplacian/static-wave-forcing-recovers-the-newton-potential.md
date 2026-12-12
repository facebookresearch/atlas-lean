# Static wave forcing recovers the Newton potential in finite local time

Let $f$ be a smooth, compactly supported real function on $\mathbb R^3$. The unit-speed wave with time-independent forcing $u_{tt}-\Delta_xu=f$ and zero initial displacement and velocity has the classical solution

$$u(t,x)=\frac1{4\pi}\int_{|x-y|<t}\frac{f(y)}{|x-y|}\,dy\qquad(t>0).$$

If $\operatorname{supp} f\subseteq\{|y|\le R\}$ and $|x|\le L$, then for every $t>R+L$ this is exactly the time-independent Newton potential

$$U(x)=\frac1{4\pi}\int_{\mathbb R^3}\frac{f(y)}{|x-y|}\,dy,\qquad -\Delta U=f.$$

The time bound is uniform on each bounded observation set, not on all of space. The kernel is positive for $-\Delta$; for the convention $\Delta U=f$ its sign is reversed.

## Depends on

- [Euclidean three-space](../harmonic-extension-to-a-half-space/r3.md): the distance, volume and spatial Laplacian are Euclidean in three variables.
- [Spherical mean](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md): $M_r f(x)$ is the area average of $f$ on the sphere of radius $r$ about $x$.

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/kirchhoff-formula.md): let $v(r,x)=rM_r f(x)$ be the free wave with zero displacement and initial velocity $f$. For $u(t,x)=\int_0^t v(r,x)\,dr$, the initial data vanish and $u_{tt}-\Delta u=v_t(t,x)-\int_0^t v_{rr}(r,x)\,dr=v_t(0,x)=f(x)$. Smoothness allows spatial derivatives inside the finite integral: in the unit-sphere formula they fall on the smooth input, whose derivatives are bounded on each compact range of parameters.
- [Change of variables to spherical coordinates](../../real-functions/multivariable-calculus/integral-comp-spherical-symm.md): write the time integral as $(4\pi)^{-1}\int_0^t r\int_{S^2} f(x+r\omega)\,d\omega\,dr$. The Euclidean volume element has factor $r^2$, so this is precisely the displayed ball integral with kernel $1/r$; the apparent pole is locally integrable since $\int_0^\varepsilon r\,dr<\infty$. For $|x|\le L$ and $y$ in the support, $|x-y|\le L+R$. Hence the ball contains all the source past that time. Around any fixed $x$ take $L>|x|$; on a whole spatial neighborhood and for all later times $u=U$ and $u_{tt}=0$. The forced wave equation there gives $-\Delta U=f$ pointwise.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=276), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Deriving the three-dimensional Poisson potential from the forced wave formula is posed as an exercise in Chapter 7, Problem 9, printed p. 266. See §9.1.2, (9.1.11)–(9.1.13), p. 284, for the spherical and time-delayed formulas, and §7.2.3, (7.2.10)–(7.2.13), p. 255, for the Laplacian convention.
