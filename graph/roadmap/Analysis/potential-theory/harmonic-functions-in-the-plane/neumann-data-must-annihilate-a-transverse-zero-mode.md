# Neumann data on a half-strip must annihilate a transverse zero mode

Consider the half-strip $0<x<L$, $y>0$, with $L>0$. Prescribe real homogeneous side conditions

$$\alpha_0 u_x(0,y)-\alpha u(0,y)=0,\qquad \beta_0 u_x(L,y)+\beta u(L,y)=0,$$

where neither pair of coefficients is zero, and prescribe $u_y(x,0)=g(x)$ on the finite edge. Suppose $X_0$ is a nonzero real solution of $-X_0''=0$ with the same two side conditions. If there is a bounded harmonic solution $u$ with classical derivatives through order two continuous up to the boundary on each finite-height slab, then necessarily

$$\int_0^L g(x)X_0(x)\,dx=0.$$

For Neumann conditions on both sides, one may take $X_0=1$, and the condition is zero total flux at the finite edge. For general side conditions it is the projection on $X_0$, not necessarily the ordinary mean, that must vanish. This is a necessary condition, not an existence assertion.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): the interior equation here is $u_{xx}+u_{yy}=0$.
- [Continuous derivatives up to the boundary](../green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): use endpoint traces of the classical derivatives on each bounded slab; the condition on the finite edge uses the derivative in increasing height.

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): set $U(y)=\int_0^L u(x,y)X_0(x)\,dx$. Differentiating at fixed endpoints gives $U^{\prime\prime}(y)=\int_0^L u_{yy}X_0\,dx$ for $y>0$ and $U^{\prime}(0+)=\int_0^L gX_0\,dx$ by continuity of the derivative trace.
- [Green's second identity](../green-s-identities-and-green-s-functions/second-green-identity.md): on a horizontal interval the boundary term $[u_x X_0-u X_0^{\prime}]_0^L$ vanishes because both traces obey the same separated condition at each end. Hence $U^{\prime\prime}=-\int_0^L uX_0^{\prime\prime}\,dx=0$. The affine function $U$ is bounded on the entire positive height axis, so its slope must vanish.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=227), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.3, Remark 6.2.2(d)–(e), pp. 216–217: the zero transverse eigenvalue is exceptional for Neumann data on the finite edge, and that datum must be orthogonal to its eigenfunction. See also Remark 6.2.2(a), p. 216, on boundedness of the zero-mode height factor.
