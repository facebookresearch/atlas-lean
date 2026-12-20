# Conjugate points and moving Dirichlet norms

Let $q\in C^1(\mathbb R;\mathbb R)$. For every starting point $x$, let $s(t,x)$ solve the same equation at the same energy,

$$s_{tt}(t,x)+q(t)s(t,x)=0,\qquad s(x,x)=0,\qquad s_t(x,x)=1.$$

Assume $s(\cdot,x)$ has a zero strictly to the right of every start $x$, and denote its **first** such zero by $F(x)$. In the fixed spatial coordinate observe the two labeled functions

$$F(x),\qquad M(x)=\int_x^{F(x)}s(t,x)^2\,dt.$$

These records determine $q$ on the whole line. The terminal slope does not give an independent record: $F'(x)>0$ and $s_t(F(x),x)=-1/\sqrt{F'(x)}$. The next-zero map and this terminal slope alone do **not** determine $q$, even among smooth periodic potentials.

Here is a reconstruction for exact data known to arise from such a $q$. Both records are $C^3$, $M>0$, and they satisfy

$$M^{(3)}+4qM'+2q'M=2\big((F')^2-1\big).$$

Choose any $x_0$ and compute

$$J(x)=\int_{x_0}^{x}M(t)\big(F'(t)^2-1\big)\,dt,\qquad z(x)=\int_{x_0}^{x}\frac{dt}{M(t)}.$$

Let $T=z(F(x_0))>0$ and let $X$ be the inverse of $z$ on $[0,T]$ (that is, $X:[0,T]\to[x_0,F(x_0)]$). Find the **lowest Dirichlet eigenvalue** $C$ of the known operator $-d^2/dz^2-J(X(z))$ on $[0,T]$. Then, at every $x\in\mathbb R$,

$$q(x)=\frac{C+J(x)-\tfrac12 M(x)M''(x)+\tfrac14 M'(x)^2}{M(x)^2}.$$

Only one regular Dirichlet problem on one measured gap is needed. No high-energy limit, unknown spectral scale or boundary behavior at infinity enters this formula. It asserts recovery on the range of the data map, not that arbitrary positive $M$ and increasing $F$ are admissible.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/lowest-eigenvalue-minimum.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Implicit function theorem](../../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)
- [The eigenfunction of index $n$ has $n$ interior zeros](zeros-of-the-eigenfunction-with-index-n.md)

## Expansion

A good expansion links:

- a page stating that $s(t,x)=u(x)v(t)-v(x)u(t)$ for two solutions $u,v$ of $y''+qy=0$ with Wronskian $uv'-u'v=1$ (the constant Wronskian is Teschl, §9.1, (9.5)–(9.6), printed p. 218);
- a page stating that the first zero $F$ is $C^3$, with $F'(x)=s_t(F(x),x)^{-2}$;
- a page on differentiating an integral whose limits and integrand depend on the parameter;
- a page stating the identity $M^{(3)}+4qM'+2q'M=2((F')^2-1)$ and its primitive;
- a page on the change of variables $y=\sqrt M\,w(z)$, $z'=1/M$ (Teschl, §9.1, Problem 9.4, printed pp. 222–223, poses the general form);
- a page on the periodic potentials $q_d=(\theta')^2+\tfrac12\Big(\theta'''/\theta'-\tfrac32(\theta''/\theta')^2\Big)$ for the phases $\theta(t)=t+d\sin 4t$, $|d|<\tfrac14$, with equal next-zero maps and terminal slopes.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), §9.1, Theorem 9.1, printed p. 218, for existence and uniqueness of the solution with specified initial data, which defines $s(\cdot,x)$. The main result is derived here.
