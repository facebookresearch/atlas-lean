# Global domain rigidity and the constant conformal trace classification

Let $D\subsetneq\mathbb C$ be a simply connected domain containing a nonempty open straight
segment $I$. Fix Euclidean coordinates by a translation and rotation so that $I$ lies on $y=0$.
Write $r_D(z)=|f'(0)|$ for the conformal radius, where $f:\mathbb D\to D$ is a biholomorphism
from the open unit disc with $f(0)=z$. The exact traces

$$
R(x)=r_D(x),\qquad g(x)=\partial_y r_D(x),\qquad x\in I,
$$

with the normal pointing in the direction of **increasing** $y$, determine $D$ in the fixed
coordinates. Two such domains with identical data on $I$ are equal, not merely
conformally equivalent. No regularity of $\partial D$ is assumed. The traces must come from
such a domain. This is not an existence criterion for arbitrary functions.

Fix $x_0\in I$ and normalize the Riemann map $F:D\to\mathbb D$ by $F(x_0)=0$ and $F'(x_0)>0$
real. Set $u=-\log R$, $v=-g/R$, $\rho=R(x_0)$ and $h=u'(x_0)-iv(x_0)$. The data determine the
holomorphic germ of the Schwarzian $s=(F''/F')'-\tfrac12(F''/F')^2$ at $x_0$. Let $A,B$ be the
holomorphic solution germs of $Y''+sY/2=0$ with initial data

$$
(A(x_0),A'(x_0))=(0,1/\sqrt{\rho}),\qquad
(B(x_0),B'(x_0))=(\sqrt{\rho},-h\sqrt{\rho}/2).
$$

Then $F=A/B$ near $x_0$. Its inverse germ at zero has a unique holomorphic continuation to the
whole unit disc, and the image of that continuation is $D$.

If $R=R_0>0$ and $g=g_0$ are constant on $I$, then $|g_0|\le 2$. The complete list is as follows:

- For $|g_0|<2$, the domain is the strip $a< y< b$, where

    $$
    \theta=\arccos(g_0/2),\qquad w=\frac{\pi R_0}{2\sin\theta},\qquad
    a=-\frac{w\theta}{\pi},\qquad b=a+w.
    $$

- For $g_0=2$, it is the half-plane $y>-R_0/2$.
- For $g_0=-2$, it is the half-plane $y< R_0/2$.

For every $R_0>0$ and $g_0\in[-2,2]$, the listed domain realizes that pair. The value trace
alone does not suffice in general: infinitely many strip widths give the same constant $R_0$ on
the entire real line. Among domains symmetric about the observation line, however, the value
trace alone determines the domain, even when the trace is not constant.

## Depends on

- [Plane domain](../univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Open unit disc](unit-disk.md)
- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md)
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md)
- [Holomorphic function element](../../analytic-function-spaces/analytic-continuation-and-monodromy/holomorphic-function-element.md), with germs identified by agreement near the marked point

## Proof depends on

- [Schwarzian jets from tangential and normal conformal radius data](schwarzian-jets-from-tangential-and-normal-conformal-radius-data.md)
- [Riemann mapping theorem](riemann-mapping-normalized.md)
- [An injective holomorphic map has nonvanishing derivative](../injective-holomorphic-maps/deriv-ne-zero-of-inj-on.md)
- [Square roots characterize simple connectedness of plane domains](square-roots-and-extremal-disc-maps/square-roots-characterize-simple-connectedness.md)
- [Identity theorem for analytic functions](../../cauchy-theory/identity-theorem-for-analytic-functions.md), for agreement on the segment
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md), for the real parameter along the segment
- [Open mapping theorem for Riemann surfaces](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md), for the image of a neighborhood of $x_0$
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md), for agreement of the inverse maps near zero
- [A Möbius map from the unit disk onto the upper half-plane](../bij-on-cayley-ball-upper-half-plane.md)
- [The scaled exponential maps a horizontal strip bijectively onto the right half-plane](exponential-of-a-horizontal-strip-onto-the-right-half-plane.md)
- [The complex exponential is its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule for derivatives](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

Separate the local reconstruction from the uniqueness of continuation on the disc. For constant
traces, distinguish horizontal translation invariance from the radius formulas for a strip and
the two orientations of a half-plane.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132),
  §3.4, (3.89), printed p. 120 (not read; unverified), for the convention for the conformal
  bijection from the upper half-plane to the unit disc used for strip and half-plane radii.
- The reconstruction, uniqueness and classification of constant traces are derived here.
