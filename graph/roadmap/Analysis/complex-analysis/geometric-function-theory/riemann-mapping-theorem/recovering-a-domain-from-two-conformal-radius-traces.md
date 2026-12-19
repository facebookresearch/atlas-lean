# Recovering a domain from two conformal-radius traces

Let $D\subsetneq\mathbb C$ be a simply connected domain containing a nonempty open straight segment $I$. Choose fixed Euclidean coordinates by a translation and rotation so that $I$ lies on $y=0$, and measure the normal derivative in the direction of **increasing** $y$. Write $r_D(z)$ for the conformal radius at $z$, the modulus of the derivative at zero of a biholomorphism $\mathbb D\to D$ taking zero to $z$. The two functions

$$R(x)=r_D(x),\qquad g(x)=\partial_y r_D(x),\qquad x\in I,$$

determine $D$ in the given coordinates, not merely up to conformal equivalence. There is no regularity assumption on $\partial D$. The assertion is for exact traces known to come from such a domain, not an existence test for arbitrary pairs of functions.

Here is a reconstruction. Set $u(x)=-\log R(x)$ and $v(x)=-g(x)/R(x)$. For any Riemann map $F:D\to\mathbb D$, its Schwarzian derivative $S F=(F''/F')'-\tfrac12(F''/F')^2$ satisfies on $I$

$$S F=u''-2e^{2u}-i v'-\tfrac12(u'-iv)^2.$$

At a chosen $x_0\in I$ normalize $F(x_0)=0$, $F'(x_0)>0$. Then $F'(x_0)=1/R(x_0)$ and $F''(x_0)=(u'(x_0)-iv(x_0))F'(x_0)$. These data give a linear second-order ODE for recovering the germ of $F$. Its inverse germ at zero has a unique holomorphic continuation to the whole unit disc, whose image is $D$.

**Constant traces.** If $R(x)=R_0>0$ and $g(x)=g_0$ on $I$, then $|g_0|\le2$. For $|g_0|<2$ the domain is exactly the parallel strip $a<y<b$, with

$$\theta=\arccos(g_0/2),\qquad w=\frac{\pi R_0}{2\sin\theta},\qquad a=-\frac{w\theta}{\pi},\qquad b=a+w.$$

For $g_0=2$ it is the half-plane $y>-R_0/2$; for $g_0=-2$ it is $y<R_0/2$. Every listed case occurs. The value trace alone, even on a whole line, is insufficient in general: one fixed $R_0$ occurs for strips of infinitely many different widths. But among domains symmetric about the observation line the value trace alone determines the domain.

## Depends on

- [Open unit disc](unit-disk.md)
- [Riemann mapping theorem](riemann-mapping-normalized.md)
- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md)

## Proof depends on

- [The Wirtinger derivative with respect to z̄](../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md)
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)

## Expansion

A good expansion links:

- A page defining the conformal radius of a proper simply connected plane domain at a point.
- A page defining the Schwarzian derivative of a locally injective holomorphic function.
- The conformal radius in terms of an arbitrary Riemann map $F$: $r_D=(1-|F|^2)/|F'|$.
- The equations $\Delta U=4e^{2U}$ and $S F=2(U_{zz}-U_z^2)$ for $U=-\log r_D$ and any Riemann map $F$.
- The conformal radius of a half-plane, via the conformal bijection from the upper half-plane to the unit disc (Teschl, §3.4, (3.89), printed p. 120), and of a parallel strip.
- Rigidity in the Schwarz lemma: a biholomorphism of the unit disc fixing zero is a rotation.
- Existence of a holomorphic square root of a nowhere-zero holomorphic function on a disc.
- [Open mapping theorem for Riemann surfaces](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), §3.4, (3.89), printed p. 120, for the conformal bijection from the upper half-plane to the unit disc, the convention used for the radii of the strips and half-planes.

The main result is derived here.
