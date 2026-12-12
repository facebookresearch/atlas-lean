# Polar Cauchy–Riemann equations and radial real parts

Near a point $p\ne0$, choose polar coordinates $z=re^{i\theta}$ with a continuous choice of angle. Write $f(re^{i\theta})=u(r,\theta)+iv(r,\theta)$, with $u,v$ continuously differentiable. In these coordinates the Cauchy–Riemann equations are

$$u_r=\frac{1}{r}v_\theta,\qquad v_r=-\frac{1}{r}u_\theta.$$

If the real part depends only on $r$, the local holomorphic solutions are exactly

$$f(z)=c\bigl(\log r+i\theta\bigr)+b,\qquad c\in\mathbb R,\quad b\in\mathbb C.$$

The logarithm here uses the chosen local angle. No global branch on the punctured plane is asserted.

## Depends on

- [Argument of a complex number](../../../special-functions/elementary-transcendental-functions/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md): shrink about $p$ so that $r$ and $\theta$ range over a product of intervals with $r>0$ and angle width less than $2\pi$.
- [Holomorphic function](holomorphic-function.md): holomorphy concerns the complex variable $z$, whereas the displayed partial derivatives use real variables $r,\theta$.

## Proof depends on

- [Complex differentiability implies the Cauchy–Riemann equations](cauchy-riemann-equations-at-a-point.md) and [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): in Cartesian coordinates the equations read $f_y=i f_x$. Substitution of $x=r\cos\theta$ and $y=r\sin\theta$ gives $f_r=f_x\cos\theta+f_y\sin\theta$ and $f_\theta/r=-f_x\sin\theta+f_y\cos\theta$. Thus $f_y=i f_x$ is equivalent to $f_\theta=i r f_r$: the change of frame is an invertible rotation. Separating real and imaginary parts gives the two displayed equations.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): if $u=U(r)$, then $v_r=0$ implies $v=V(\theta)$ on the polar rectangle. The remaining equation is $rU'(r)=V'(\theta)$. The variables vary independently, so both sides are one real constant $c$. It follows that $U(r)-c\log r$ and $V(\theta)-c\theta$ have zero derivative on their intervals and hence are constant.
- [Continuous partial derivatives satisfying the Cauchy–Riemann equations give complex differentiability](cauchy-riemann-sufficient-condition.md): conversely the displayed solutions have smooth local polar components with $u_r=c/r$, $v_\theta=c$ and $u_\theta=v_r=0$. The smooth inverse coordinate change gives continuous Cartesian partials satisfying the Cartesian equations, hence the functions are holomorphic.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=29), v1.10 (November 5, 2026), §2.1. The polar equations and the classification when the real part is independent of the angle are posed as an exercise in Exercise 2.1.8(a)–(b), printed p. 29. The separation on a polar rectangle above verifies the local classification.
