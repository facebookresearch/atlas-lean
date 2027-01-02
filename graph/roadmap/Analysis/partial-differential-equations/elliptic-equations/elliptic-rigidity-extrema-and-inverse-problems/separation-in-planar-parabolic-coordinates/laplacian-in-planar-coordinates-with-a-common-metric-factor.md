# Laplacian in planar coordinates with a common metric factor

**Lemma (Ivrii, §6.3.3, (6.3.9), p. 223, specialized to two dimensions).** Let $U\subset\mathbb{R}^2$ be open with coordinates $q=(q^1,q^2)$, and let $\Psi:U\to V$ be a smooth diffeomorphism onto the open set $V=\Psi(U)\subset\mathbb{R}^2$ with Cartesian coordinates $(x,y)$. Write $D\Psi$ for the Jacobian matrix of $\Psi$. Suppose the metric matrix is $g=(D\Psi)^T D\Psi=aI_2$, where $a:U\to(0,\infty)$ and $I_2$ is the two-by-two identity matrix. Equivalently, the Euclidean line element in the $q$ coordinates is $ds^2=a((dq^1)^2+(dq^2)^2)$. For $u\in C^2(V,\mathbb{R})$, set $v=u\circ\Psi$ and use the sign convention $\Delta u=u_{xx}+u_{yy}$. Then

$$(\Delta u)\circ\Psi=\frac{1}{a}\left(\frac{\partial^2v}{\partial(q^1)^2}+\frac{\partial^2v}{\partial(q^2)^2}\right).$$

**Proof.** Specialize the integration-by-parts argument of §6.3.3, p. 223. Write $A=D\Psi$, let $\nabla$ and $\nabla_q$ denote the Cartesian and coordinate gradients, respectively, and write $\Delta_q v=v_{q^1q^1}+v_{q^2q^2}$. Take any smooth compactly supported test function $\varphi$ on $U$ and put $w=\varphi\circ\Psi^{-1}$, which is smooth and compactly supported on $V$. By the chain rule, $\nabla_q v=A^T((\nabla u)\circ\Psi)$ and $\nabla_q\varphi=A^T((\nabla w)\circ\Psi)$. Thus

$$(\nabla u\cdot\nabla w)\circ\Psi=(\nabla_q v)^T g^{-1}\nabla_q\varphi=a^{-1}\nabla_q v\cdot\nabla_q\varphi.$$

The change of variables from $(x,y)$ to $q$ has density $|\det A|=\sqrt{\det g}=a$, so the factor $a^{-1}$ cancels in the gradient integral. Integrating by parts first on $V$ and then on $U$ gives

$$\int_U a\big((\Delta u)\circ\Psi\big)\varphi\,dq=-\int_V\nabla u\cdot\nabla w\,dx\,dy=-\int_U\nabla_q v\cdot\nabla_q\varphi\,dq=\int_U(\Delta_q v)\varphi\,dq.$$

Both integrations by parts are along the coordinate axes and have no boundary terms because the test functions have compact support. The continuous difference $a((\Delta u)\circ\Psi)-\Delta_q v$ must vanish: if it were nonzero at a point, it would have a strict sign on a neighborhood, where a nonnegative, nonzero test function would give a nonzero integral. Dividing by $a>0$ proves the formula.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=235), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.3.2, Cartesian integration-by-parts identity (6.3.4)′, p. 222; §6.3.3, metric line element (6.3.5)″, gradient pairing (6.3.6)″, and derivation of the coordinate Laplacian (6.3.9), p. 223; §6.3.4, parabolic specialization (6.3.14)–(6.3.15), p. 225.
