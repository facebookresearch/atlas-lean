# Polar Cauchy–Riemann equations

Near a point $p\ne0$, choose polar coordinates $z=re^{i\theta}$ with a continuous choice of angle. Write $f(re^{i\theta})=u(r,\theta)+iv(r,\theta)$, with $u,v$ continuously differentiable. In these coordinates the Cauchy–Riemann equations are

$$u_r=\frac{1}{r}v_\theta,\qquad v_r=-\frac{1}{r}u_\theta.$$

## Depends on

- [Argument of a complex number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md): shrink about $p$ so that $r$ and $\theta$ range over a product of intervals with $r>0$ and angle width less than $2\pi$.
- [Holomorphic function](holomorphic-function.md): holomorphy concerns the complex variable $z$, whereas the displayed partial derivatives use real variables $r,\theta$.
- [Complex differentiability implies the Cauchy–Riemann equations](cauchy-riemann-equations-at-a-point.md): the Cartesian Cauchy–Riemann equations, which the display rewrites in polar coordinates.
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): $u_r,u_\theta,v_r,v_\theta$ are partial derivatives in the real variables $r$ and $\theta$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): $u$ and $v$ are continuously differentiable on the polar neighbourhood.

## Proof depends on

- [Complex differentiability implies the Cauchy–Riemann equations](cauchy-riemann-equations-at-a-point.md) and [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): in Cartesian coordinates the equations read $f_y=i f_x$. Substitution of $x=r\cos\theta$ and $y=r\sin\theta$ gives $f_r=f_x\cos\theta+f_y\sin\theta$ and $f_\theta/r=-f_x\sin\theta+f_y\cos\theta$. Thus $f_y=i f_x$ is equivalent to $f_\theta=i r f_r$: the change of frame is an invertible rotation. Separating real and imaginary parts gives the two displayed equations.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=29), v1.10 (November 5, 2026), §2.1. The polar equations are posed as an exercise in Exercise 2.1.8(a), printed p. 29.
