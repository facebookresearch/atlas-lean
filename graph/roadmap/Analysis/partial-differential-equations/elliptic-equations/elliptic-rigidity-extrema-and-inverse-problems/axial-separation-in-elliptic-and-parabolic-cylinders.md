# Axial separation in elliptic and parabolic cylindrical coordinates

Consider $\Delta u+k^2u=0$ in three dimensions, including the Laplace equation when $k=0$. Leave the axial coordinate $z$ unchanged and use either of the following maps for the other two coordinates:

- **Elliptic:** $x=c\cosh s\cos t$, $y=c\sinh s\sin t$ with $c>0$. Set $P(s)=c^2\sinh^2 s$ and $Q(t)=c^2\sin^2 t$.
- **Parabolic:** $x=st$, $y=(s^2-t^2)/2$. Set $P(s)=s^2$ and $Q(t)=t^2$.

Work on a local coordinate box, a product of open intervals in $s$, $t$ and $z$, with $P+Q>0$ on it, and let $u$ be twice continuously differentiable on an open set containing the image of the box. For the pullback $V(s,t,z)=u(x,y,z)$ the equation becomes

$$V_{ss}+V_{tt}+(P+Q)(V_{zz}+k^2V)=0.$$

A nonzero product $V=S(s)T(t)Z(z)$ of twice continuously differentiable factors solves this equation exactly when there are constants $\gamma,\lambda$ with

$$Z''+\gamma Z=0,\qquad S''+\big((k^2-\gamma)P+\lambda\big)S=0,\qquad T''+\big((k^2-\gamma)Q-\lambda\big)T=0.$$

The axial separation constant shifts the transverse parameter to $k^2-\gamma$. These local equations impose no boundary conditions or quantization of either constant.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Confocal parabolic coordinates in the plane](separation-in-planar-parabolic-coordinates/confocal-parabolic-coordinates-in-the-plane.md)

## Proof depends on

- [Elliptic coordinates for planar Laplace problems](separated-dirichlet-modes-in-an-ellipse/elliptic-coordinates-for-planar-laplace-problems.md): the elliptic coordinate map.
- [Laplace operator in confocal elliptic coordinates](separated-dirichlet-modes-in-an-ellipse/laplace-operator-in-confocal-elliptic-coordinates.md): $v_{ss}+v_{tt}=c^2(\sinh^2s+\sin^2t)(u_{xx}+u_{yy})$ at regular points.
- [Laplace operator in parabolic coordinates](separation-in-planar-parabolic-coordinates/laplace-operator-in-parabolic-coordinates.md): $v_{ss}+v_{tt}=(s^2+t^2)(u_{xx}+u_{yy})$ away from the origin.
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the axial derivatives of the pullback are those of $u$.
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): the derivatives of $S(s)T(t)Z(z)$.
- A factor of a nonzero product of functions is not identically zero (plain text).

## Related topics

- [Separated equations for the elliptic drum](separated-dirichlet-modes-in-an-ellipse/separated-equations-for-the-elliptic-drum.md): the planar case without the axial variable.
- [Paired quadratic equations for parabolic Helmholtz modes](separation-in-planar-parabolic-coordinates/paired-quadratic-equations-for-parabolic-helmholtz-modes.md): the planar parabolic case.

## Expansion

- Check the setting against Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, Appendix 8.A.5, Exercise 8.A.1, printed p. 278, and §6.3.4, (6.3.10) and (6.3.13), pp. 224–225.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=288), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026): Appendix 8.A.5, Exercise 8.A.1, printed p. 278, for the setting: the Laplace and Helmholtz equations in elliptic cylindrical and parabolic cylindrical coordinates; and §6.3.4, (6.3.10) and (6.3.13), pp. 224–225, for the elliptic and parabolic coordinate maps. NIST Digital Library of Mathematical Functions, online §12.17, (12.17.3)–(12.17.5), as checked on 20 December 2026, gives the parabolic-cylinder coordinates and the three separated Helmholtz equations. Its parameter $\sigma$ is $k^2-\gamma$ in the present notation. The elliptic-cylinder calculation is derived here.
