# Finite-strip Green identity for reflected heat kernels

**Lemma (finite-strip form of Ivrii’s §3.2.2, p. 108, and Remark 3.2.1(a)–(b), p. 109).** Let $k>0$, let $u$ be a classical solution of $u_\tau=ku_{yy}$ for $y,\tau>0$, and let $G$ be either reflected half-line heat kernel with diffusivity $k$. Fix $0<a<x<b$ and $0<\sigma<\rho<t$. Write $K(y,\tau)=G(x,y,t-\tau)$ and $B(y,\tau)=K(y,\tau)u_y(y,\tau)-K_y(y,\tau)u(y,\tau)$, where the subscript $y$ denotes differentiation in the source coordinate. Then

$$\int_a^b K(y,\rho)u(y,\rho)\,dy-\int_a^b K(y,\sigma)u(y,\sigma)\,dy=k\int_\sigma^\rho\bigl(B(b,\tau)-B(a,\tau)\bigr)\,d\tau.$$

## Proof

By symmetry, $G$ satisfies the heat equation in the source coordinate, so $K_\tau+kK_{yy}=0$. Integrate $K(-u_\tau+ku_{yy})=0$ on the strip. Integrating once in time gives the lower time slice minus the upper time slice; integrating twice in $y$ gives the spatial term $k(B(b,\tau)-B(a,\tau))$. The remaining interior integrand is $(K_\tau+kK_{yy})u$, which vanishes. Rearranging gives the identity.

## Depends on

- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Product rule in integral form](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=118), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.10), p. 107; §3.2.2, integration by parts preceding (3.2.13), p. 108; Remark 3.2.1(a)–(b), p. 109.
