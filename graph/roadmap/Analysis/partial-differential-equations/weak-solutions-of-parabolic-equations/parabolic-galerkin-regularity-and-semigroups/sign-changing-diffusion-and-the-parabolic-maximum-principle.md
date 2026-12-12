# Failure of the parabolic maximum principle for sign-changing diffusion

On the closed space–time rectangle $-2\le x\le2$, $0\le t\le1$, the polynomial

$$u(x,t)=-2xt-x^2$$

satisfies $u_t=xu_{xx}$. Its maximum is $1$, attained only at $(x,t)=(-1,1)$. Its maximum on the parabolic boundary (the initial interval and the two spatial sides) is $0$. Thus the boundary-maximum conclusion for the forward heat equation fails for this sign-changing diffusion coefficient.

## Depends on

- [Parabolic boundary of a space-time cylinder](../../heat-equation/parabolic-boundary.md): the final-time edge away from the spatial endpoints is not part of the parabolic boundary.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): time is differentiated with the spatial position held fixed.

## Proof depends on

- [Weak maximum principle for the heat equation](../../heat-equation/exists-mem-parabolic-boundary-is-max-on.md): the forward maximum argument uses $u_{xx}\le0$ at a spatial maximum and $u_t\ge0$ at a maximum on the upper time face. The first inequality yields $a u_{xx}\le0$ for nonnegative diffusion $a$, but not for $a=x<0$. Here $u_{xx}=-2$ and $u_t=-2x=xu_{xx}$ throughout. At $(-1,1)$ one has $u_t=2>0$ despite the strictly negative spatial curvature. Thus the spatial sign step, not the one-sided time derivative, is what fails.
- [Weak maximum principle for second-order uniformly parabolic operators](weak-maximum-principle-for-parabolic-operators.md): this example is outside the uniformly parabolic hypothesis. Check the two maxima directly: $u=t^2-(x+t)^2\le t^2\le1$, with equality at the top only for $x=-1$. The three parabolic boundary values are $-x^2$ initially, $4t-4$ at $x=-2$, and $-4t-4$ at $x=2$. All are nonpositive and zero is attained.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=133), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Verification, maximization and diagnosis of the proof are posed as an exercise in Chapter 3, Problem 9(a–c), printed pp. 123–124; compare §3.2.5, Theorem 3.2.3, (3.2.25)–(3.2.27), pp. 112–113.
