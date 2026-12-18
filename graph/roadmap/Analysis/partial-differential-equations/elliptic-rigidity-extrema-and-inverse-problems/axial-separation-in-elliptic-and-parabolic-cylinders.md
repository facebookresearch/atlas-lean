# Axial separation in elliptic and parabolic cylindrical coordinates

Consider $\Delta u+k^2u=0$ in three dimensions, including the Laplace equation when $k=0$. Leave the axial coordinate $z$ unchanged and use either of the following maps for the other two coordinates:

- **Elliptic:** $x=c\cosh s\cos t$, $y=c\sinh s\sin t$ with $c>0$. Set $P(s)=c^2\sinh^2 s$ and $Q(t)=c^2\sin^2 t$.
- **Parabolic:** $x=st$, $y=(s^2-t^2)/2$. Set $P(s)=s^2$ and $Q(t)=t^2$.

Work on a local coordinate box with $P+Q>0$. For the pullback $V(s,t,z)=u(x,y,z)$ the equation becomes

$$V_{ss}+V_{tt}+(P+Q)(V_{zz}+k^2V)=0.$$

A nonzero product $V=S(s)T(t)Z(z)$ of twice continuously differentiable factors solves this equation exactly when there are constants $\gamma,\lambda$ with

$$Z''+\gamma Z=0,\qquad S''+\big((k^2-\gamma)P+\lambda\big)S=0,\qquad T''+\big((k^2-\gamma)Q-\lambda\big)T=0.$$

The axial separation constant shifts the transverse parameter to $k^2-\gamma$. These local equations impose no boundary conditions or quantization of either constant.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in Cartesian coordinates the three-dimensional Laplacian is $u_{xx}+u_{yy}+u_{zz}$.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the functions and derivatives are taken on open coordinate patches; no regularity across a degenerate coordinate locus is asserted.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the chain rule twice. In both maps $x_{ss}+x_{tt}=y_{ss}+y_{tt}=0$. For the elliptic map the two gradient rows are $(c\sinh s\cos t,-c\cosh s\sin t)$ and $(c\cosh s\sin t,c\sinh s\cos t)$; for the parabolic map they are $(t,s)$ and $(s,-t)$. Each pair is orthogonal with squared lengths $P+Q$. Consequently $V_{ss}+V_{tt}=(P+Q)(u_{xx}+u_{yy})$ at the mapped point. The axial derivative is unchanged, giving the pullback equation.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): insert the product and first fix $s,t$ at a point with $ST\ne0$. The coefficient of $Z''$ there is $(P+Q)ST\ne0$, so the equation gives $Z''=-\gamma Z$ for all $z$ with one constant $\gamma$. Now fix any $z$ with $Z(z)\ne0$. With $d=k^2-\gamma$, the equation reads $T(S''+dPS)+S(T''+dQT)=0$. Fixing one point with $T\ne0$ yields $S''+dPS=-\lambda S$ for all $s$; fixing one with $S\ne0$ then gives $T''+dQT=\lambda T$ for all $t$. Substitution proves the converse, including $d=0$ and points where a factor vanishes.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=288), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The cylindrical calculation is posed as an exercise in Appendix 8.A.5, Exercise 8.A.1, printed p. 278. For the two coordinate maps and planar Laplacians see §6.3.4, (6.3.10)–(6.3.15), pp. 224–225; for the planar Helmholtz equations see §§8.A.3–8.A.4, pp. 277–278.
