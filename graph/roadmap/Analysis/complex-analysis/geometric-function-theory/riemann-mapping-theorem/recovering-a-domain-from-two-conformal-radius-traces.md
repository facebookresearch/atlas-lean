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

- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md): all coordinates refer to the physical plane of the marked segment, and both directions of a Riemann map are holomorphic. The sign of the normal derivative is part of the data: reflection reverses it. The radius itself is unchanged by rigid motions and is multiplied by the local derivative modulus under a biholomorphic change of physical domain, by the chain rule in its definition.

## Proof depends on

- [Riemann mapping theorem](riemann-mapping-normalized.md): the normalized map exists for every marked point of a proper simply connected domain. Two choices of inverse disc parametrization with the same center differ by a rotation of the disc: adjust one derivative to be positive real and use normalized uniqueness. In particular the conformal radius is well defined. For any fixed map $F:D\to\mathbb D$ and point $z\in D$, the disc automorphism $w\mapsto(w-F(z))/(1-\overline{F(z)}w)$ followed by a rotation re-centers $F$ at $z$. Differentiation gives the field identity

$$r_D(z)=\frac{1-|F(z)|^2}{|F'(z)|}.$$

Consequently this field is positive and real analytic at every interior point. Define $U=-\log r_D$ on the domain. The given functions $u,v$ are exactly $U|_I,U_y|_I$. Only tangential derivatives of these two traces will be needed.
- [The Wirtinger derivative with respect to z̄](../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md): use $\partial_z=(\partial_x-i\partial_y)/2$, $\partial_{\bar z}=(\partial_x+i\partial_y)/2$. Put $A=F''/F'$ and $B=F'\bar F/(1-|F|^2)$. From $U=\log|F'|-\log(1-|F|^2)$ one has $U_z=A/2+B$. Direct differentiation gives $B_z=AB+B^2$ and $B_{\bar z}=|F'|^2/(1-|F|^2)^2=e^{2U}$. It follows that $\Delta U=4e^{2U}$ and $2(U_{zz}-U_z^2)=A'-A^2/2=S F$. Along the line, $U_{xx}=u''$, $U_{xy}=v'$, and $U_{yy}=4e^{2u}-u''$. Inserting these into the two Wirtinger derivatives proves the trace formula. At the normalized point $B=0$, so $A=2U_z=u'-iv$ there; the radius identity supplies the asserted positive first derivative. This proves the jet formulas without assuming that the values of the radius off the segment are known.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): denote the recovered Schwarzian on the segment by $s(x)$ and solve $Y''+sY/2=0$ twice near $x_0$. Take $Y_1(x_0)=0$, $Y_1'(x_0)=F'(x_0)$ and $Y_2(x_0)=1$, $Y_2'(x_0)=-F''(x_0)/(2F'(x_0))$. These are ordinary linear initial-value problems with continuous complex coefficients, equivalently real first-order systems. Their ratio gives $F$ near $x_0$ on the segment. Indeed, for the genuine normalized map take a local holomorphic square root $Y_2=(F'(x_0)/F')^{1/2}$ equal to one at $x_0$ (the power series of the square root at one works after shrinking the disc). Then $Y_2'/Y_2=-A/2$ gives $Y_2''/Y_2=-S F/2$. The product $Y_1=F Y_2$ solves the same equation because $F''Y_2+2F'Y_2'=0$. Both match the specified data, hence agree on the segment with the solutions by uniqueness. Division is valid near $x_0$ since $Y_2(x_0)=1$. Since an analytic function’s real derivatives along the segment are its complex derivatives there, the recovered values give the entire Taylor germ of $F$ at $x_0$.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): if two domains furnish those data, their normalized maps agree as germs at $x_0$. Inverting the common germ is legitimate since the derivative is nonzero. Their inverse maps are holomorphic on the **same connected disc**, and agree on a neighborhood of zero. The identity theorem gives equality everywhere on the disc, and taking images gives equality of the original domains. Equivalently, the inverse germ determined by the initial-value calculation continues to that disc because the data came from a domain, and the image of its continuation reconstructs the domain. This reasoning does not continue either forward map across the boundary of its domain.

For constant traces each sufficiently small real translate $D+h$ has the same constant traces as $D$ on the nonempty overlapping segment $I\cap(I+h)$, by translation of the radius field. Thus $D+h=D$ for all sufficiently small real $h$. Any real translation is a finite sum of such translations, so $D$ is horizontally translation invariant. Its projection on the imaginary axis is an open interval by openness and connectedness; it contains zero. Each height in that interval contains the whole horizontal line. The interval cannot be all of $\mathbb R$ since $D$ is proper. The only possibilities are therefore a strip or one of the two half-planes with horizontal boundary.
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): for the calibration, disc automorphisms taking a point to zero have derivative modulus $1/(1-|w|^2)$ there (the zero point uses the identity). Applying the radius identity to the half-plane map $C(Z)=(i-Z)/(i+Z)$ gives $r_{\mathbb H}(Z)=2\operatorname{Im} Z$: $1-|C(Z)|^2=4\operatorname{Im} Z/|i+Z|^2$ and $|C'(Z)|=2/|i+Z|^2$. Thus the upper and lower translated half-planes yield the two slopes and intercepts above. For $a<y<b$, use $Z=\exp(\pi(z-ia)/(b-a))$, a biholomorphism to $\mathbb H$ since the argument ranges once through $(0,\pi)$ and the radius through $(0,\infty)$. With $w=b-a$ this gives

$$r_D(x+iy)=\frac{2w}{\pi}\sin\!\left(\frac{\pi(y-a)}{w}\right),\qquad \partial_y r_D(x+iy)=2\cos\!\left(\frac{\pi(y-a)}{w}\right).$$

As $a<0<b$, the angle at the observation line lies in $(0,\pi)$, so inverting the cosine gives exactly the unique edges stated. Conversely these formulas realize every listed pair. For fixed $R_0$ vary $\theta$ over $(0,\pi/2]$ and choose $w,a,b$ as in the statement; the value trace is identical for all $x$, but the width varies over $[\pi R_0/2,\infty)$. Finally a domain invariant under complex conjugation has $r_D(x-iy)=r_D(x+iy)$: conjugating an inverse disc parametrization in both variables preserves its derivative modulus and conjugates its center. Hence $g=0$ on the segment for such domains, and the two-trace uniqueness theorem applies to two symmetric domains with the same value trace. No symmetry is implied by merely dropping the normal reading.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), §3.4, (3.89), printed p. 120, for the conformal bijection from the upper half-plane to the unit disc used in the radius calibration. The Schwarzian and initial-jet formulas, global inverse-domain uniqueness, constant-trace classification and one-trace comparisons are deductions here.
