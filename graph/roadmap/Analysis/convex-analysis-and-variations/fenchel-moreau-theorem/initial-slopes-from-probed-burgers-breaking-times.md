# Initial slopes from probed Burgers breaking times

Let $f$ be a smooth real initial velocity on the circle of circumference $2\pi$. For each labeled $p=(p_1,p_2)$ with $|p|\le R$, start an independent inviscid Burgers flow from $f_p(x)=f(x)-p_1\sin x+p_2\cos x$. Observe **only the first breaking time** $T(p)$, the endpoint of classical evolution, using $T(p)=\infty$ for a flow that never breaks. Neither the breaking position nor a terminal spatial profile is observed. The origin and orientation of the probing modes are calibrated.

Write $B(p)=1/T(p)$ with $1/\infty=0$, $n(x)=(\cos x,\sin x)$, and $h=-f'$. For a realizable record form the upper envelope

$$ U_R(x)=\min_{|p|\le R}\big(B(p)-p\cdot n(x)\big).$$

Here $B(p)=\max_x\big(h(x)+p\cdot n(x)\big)$ (the first breaking time of $f_p$ is $-1/\min f_p'$, and $\infty$ when $f_p$ is constant). The velocity is uniquely determined up to an additive constant in the smooth class **if and only if** $\int U_R\,dm=0$, where $dm=dx/(2\pi)$. In this case $h=U_R$. Otherwise there are infinitely many different smooth slopes with the same record, even if one changes the slope only on a single open arc.

For a given slope $h$, the record of $h$ on the disk $|p|\le R$ determines $h$ in this sense exactly when $R\ge R_*(h)$, where

$$ R_*(h)=\max_x\sqrt{h'(x)^2+\max(0,K(x))^2},\qquad K(x)=\sup_{y\ne x}\frac{h(y)-h(x)-h'(x)\sin(y-x)}{1-\cos(y-x)},$$

with $y\ne x$ on the circle.

## Depends on

- [Classical `C¹` solution of a scalar conservation law](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/is-classical-c1-solution.md): the first breaking time is the end of the classical solution of $u_t+uu_x=0$ from $f_p$.

## Expansion

A good expansion links:

- The first breaking time of a smooth periodic initial velocity $g$ is $-1/\min g'$ when $\min g'<0$, and the classical solution is global when $g$ is constant; hence the formula for $B(p)$.
- The contact criterion: a realizing slope lies below $U_R$, with equality at $x$ exactly when some probe $|p|\le R$ attains its maximum at $x$.
- Taylor's formula with a uniform remainder on the circle, which makes $K$ finite and continuous.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=360), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.1, (12.1.1), (12.1.3) and (12.1.6), printed pp. 350–351, for the forward transport equation, characteristics and conservation form.

The main result is derived here.
