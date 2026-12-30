# Interval drift and diffusivity from two cooling moments

On a known bounded interval $I=(l,r)$ consider the Dirichlet evolution $T_t=LT$, $Lf=a f''+b f'$, with initial temperature one and zero endpoint temperatures for $t>0$. The coefficients are real and smooth up to both endpoints, with $a>0$ everywhere on $[l,r]$. The evolution is taken as $T(t)=e^{-tA}1$ for $t>0$: with $p(x)=\exp\int_l^x b/a$ and $\rho=p/a$, $A$ is the nonnegative self-adjoint operator on $L^2(I,\rho\,dx)$ represented by the closed form $\int_I p\,\overline{g'}f'\,dx$ on $H^1_0(I)$, and $e^{-tA}$ is given by the Borel functional calculus. For $t>0$, $T(t)$ has a continuous representative $x\mapsto T(t,x)$ on $[l,r]$. The spatial coordinate and the time unit are fixed. Observe just the two spatial profiles

$$u(x)=\int_0^\infty T(t,x)\,dt,\qquad w(x)=2\int_0^\infty t T(t,x)\,dt,\qquad v=w-u^2.$$

Both integrals converge absolutely for every $x\in[l,r]$.

Then $u,w$ determine **both** $a$ and $b$. The smooth function $v$ has a unique critical point $z$, a strict maximum. Away from $z$, including at the endpoints by one-sided differentiation, set

$$c=-\frac{v''+2(u')^2}{v'},\qquad a=-\frac1{u''+cu'},\qquad b=ac.$$

At $z$ there is no ambiguity in the missing value of $c$. If $u'(z)\ne0$, the zero of $v'$ is simple and $c(z)=-[v^{(3)}+4u'u'']/v''$ there. If $u'(z)=0$, the zero of $v'$ is exactly cubic and

$$v^{(4)}(z)=-4u''(z)^2<0,\qquad c(z)=-\frac{v^{(5)}(z)+12u''(z)u^{(3)}(z)}{v^{(4)}(z)}.$$

**Range test.** Given real smooth $u,w$ on the closed interval, form $v=w-u^2$ and $N=v''+2(u')^2$. These are records of such an experiment exactly under the following conditions:

1. $u$ and $v$ vanish at both endpoints. The derivative $v'$ has precisely one zero on the closed interval, an interior point $z$.
2. At $z$, $v'$ has order $k=1$ if $u'(z)\ne0$, or order $k=3$ if $u'(z)=0$. Also $N^{(j)}(z)=0$ for $0\le j<k$.
3. With $c=-N/v'$ extended smoothly at $z$ by cancellation, $u''+cu'<0$ throughout $[l,r]$.

This is exact identification, not a uniform stability estimate from four derivatives, even at constant coefficients: on $I=(-1,1)$ there are smooth coefficient pairs $(a_\delta,b_\delta)$, $0<\delta<1$, with $1/3\le a_\delta\le1$ and $|b_\delta|\le1/2$ on $[-1,1]$, whose records converge in $C^4([-1,1])$ as $\delta\to0$ to the records of the constant coefficients $a=1/2$, $b=0$. Yet $0$ is the critical point of $u$ and of every $v$ in this family, and $b_\delta(0)$ is the same positive number for every $\delta$.

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](../../elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/nondivergence-uniformly-elliptic-operator.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md)
- [Poincaré inequality on W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Uniqueness for scalar linear equations through an integrating factor](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md)
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md)

## Expansion

A good expansion links:

- The form $\int_I p\,\overline{g'}f'\,dx$ on $H^1_0(I)$ is closed, and the operator $A$ it represents has spectrum bounded below by a positive constant.
- The profiles are the Dirichlet solutions: $Lu=-1$ and $Lw=-2u$ with $u=w=0$ at both endpoints, i.e. $u=A^{-1}1$ and $w=2A^{-2}1$.
- Existence and uniqueness of smooth solutions of $Lf=-\psi$ with zero endpoint values.
- The equation $Lv=-2a(u')^2$ for $v=w-u^2$.
- $v'$ has a unique zero, an interior strict maximum of $v$.
- The formulas for $c$, $a$ and $b$ away from $z$, and for $c(z)$ when $u'(z)\ne0$ and when $u'(z)=0$.
- Necessity and sufficiency of the three conditions of the range test.
- The family $(a_\delta,b_\delta)$ on $(-1,1)$ with records converging in $C^4$ and constant $b_\delta(0)>0$.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md)
- [Poincaré inequality on W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Uniqueness for scalar linear equations through an integrating factor](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md)
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md)
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), §9.1, (9.1)–(9.2), printed p. 217, for the weighted Sturm–Liouville expression and Hilbert space. The main result is derived here.
