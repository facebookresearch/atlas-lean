# Failure of the parabolic maximum principle for sign-changing diffusion

On the closed space–time rectangle $-2\le x\le2$, $0\le t\le1$, the polynomial

$$u(x,t)=-2xt-x^2$$

satisfies $u_t=xu_{xx}$. It is an example where the conclusion of the weak maximum principle fails for the equation $u_t=xu_{xx}$, whose diffusion coefficient $x$ changes sign on the rectangle.

## Depends on

- [Parabolic boundary of a space-time cylinder](../../heat-equation/parabolic-boundary.md): the final-time edge away from the spatial endpoints is not part of the parabolic boundary.
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): time is differentiated with the spatial position held fixed.
- [Weak maximum principle for the heat equation](../../heat-equation/exists-mem-parabolic-boundary-is-max-on.md): the conclusion that fails, namely that the maximum over the rectangle is attained on the parabolic boundary.

## Proof depends on

- [Parabolic boundary of a space-time cylinder](../../heat-equation/parabolic-boundary.md): $u_t=-2x$ and $u_{xx}=-2$ give the equation. Writing $u=t^2-(x+t)^2$ shows that $u\le0$ on the parabolic boundary while $u>0$ at some points of the top edge away from the two sides.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=133), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The polynomial, the equation it solves and the failure of the maximum principle for this equation come from Chapter 3, Problem 9(a–c), printed pp. 123–124, posed as an exercise; compare §3.2.5, Theorem 3.2.3, (3.2.25)–(3.2.27), pp. 112–113.
