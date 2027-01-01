# Dirichlet heat moments and the order of the variance peak

Fix a bounded interval $I=(l,r)$ with $l < r$, its spatial coordinate and the
time unit. Let $a,b$ be smooth real functions on $[l,r]$ with $a>0$ everywhere.
For $Lf=af''+bf'$ put

$$
p(x)=\exp\left(\int_l^x \frac{b(s)}{a(s)}\,ds\right),\qquad \rho=p/a.
$$

On $L^2(I,\rho\,dx)$ let $A$ be the nonnegative self-adjoint operator
represented by the closed form

$$
q(g,f)=\int_I p\,\overline{g'}f'\,dx,\qquad f,g\in H^1_0(I).
$$

The Dirichlet evolution $T_t=LT$ is $T(t)=e^{-tA}1$ by Borel functional
calculus. The initial temperature is one in the weighted $L^2$ space.
Only for $t>0$ do we impose zero endpoint values.

For each $t>0$ the temperature has a continuous representative $T(t,x)$
on $[l,r]$. The two integrals

$$
u(x)=\int_0^\infty T(t,x)\,dt,\qquad
w(x)=2\int_0^\infty tT(t,x)\,dt
$$

converge absolutely at every $x\in[l,r]$. The profiles $u=A^{-1}1$ and
$w=2A^{-2}1$ are the unique smooth solutions on $[l,r]$ of

$$
Lu=-1,\qquad Lw=-2u,\qquad u(l)=u(r)=w(l)=w(r)=0.
$$

The variance profile $v=w-u^2$ satisfies $Lv=-2a(u')^2$. Its derivative
has exactly one zero on $[l,r]$, a strict maximum point $z\in(l,r)$ of $v$.
The one-sided derivatives satisfy $v'(l)>0$ and $v'(r) < 0$.

- If $u'(z)\ne 0$, then $v''(z)=-2u'(z)^2 < 0$, so the zero of $v'$ is simple.
- If $u'(z)=0$, then $v''(z)=v^{(3)}(z)=0$ and
  $v^{(4)}(z)=-4u''(z)^2 < 0$, so the zero of $v'$ has order three.

## Depends on

- [Nondivergence-form uniformly elliptic operator](../../elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/nondivergence-uniformly-elliptic-operator.md) with the sign convention for $-L$
- [Zero-boundary Sobolev spaces](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md)
- [Spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Elements of $H^1_0(0,1)$ as primitives of square-integrable derivatives](../../elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md)
- [Poincaré inequality for zero-boundary Sobolev spaces](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Existence and uniqueness for steady weak diffusion on the unit interval](../../elliptic-equations/weak-solutions-of-elliptic-equations/weak-diffusion-exists-unique.md) after rescaling, with coefficient $p$ and weighted forcing
- [Uniqueness for scalar linear equations through an integrating factor](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md) for a prescribed initial derivative

## Expansion

Separate the spectral gap and pointwise integration of the semigroup from
smooth solvability of the Dirichlet problem $Lf=-\psi$ for smooth $\psi$.
Distinguish the two possible orders of the zero of $v'$.

## Sources

- The moment identities and the order of the maximum are derived here.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), §9.1, (9.1)–(9.2), printed p. 217, for the weighted Sturm–Liouville expression and Hilbert space (not read; unverified).
