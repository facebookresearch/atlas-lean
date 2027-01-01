# Schwarzian jets from tangential and normal conformal radius data

Let $D\subsetneq\mathbb C$ be a simply connected domain containing a nonempty open straight
segment $I$. Fix Euclidean coordinates by a translation and rotation so that $I$ lies on $y=0$.
For $z\in D$, the conformal radius $r_D(z)$ is $|f'(0)|$ for any biholomorphism
$f:\mathbb D\to D$ from the open unit disc with $f(0)=z$. This number is positive and does not
depend on the choice of $f$.

For a Riemann map, that is, a biholomorphism $F:D\to\mathbb D$, write

$$
S F=\left(\frac{F''}{F'}\right)'-\frac12\left(\frac{F''}{F'}\right)^2
$$

for its Schwarzian derivative. Put $U=-\log r_D$, $\partial_z=(\partial_x-i\partial_y)/2$ and
$\Delta=\partial_x^2+\partial_y^2$. For every such $F$, the radius and its logarithm satisfy

$$
r_D=\frac{1-|F|^2}{|F'|},\qquad \Delta U=4e^{2U},\qquad S F=2(U_{zz}-U_z^2)
$$

throughout $D$. On $I$ take the normal derivative in the direction of **increasing** $y$ and set

$$
R(x)=r_D(x),\qquad g(x)=\partial_y r_D(x),\qquad u=-\log R,\qquad v=-g/R.
$$

Then the Schwarzian on $I$ is determined by these traces:

$$
S F=u''-2e^{2u}-iv'-\tfrac12(u'-iv)^2,
$$

where primes on $u,v$ denote differentiation along $x$. At any $x_0\in I$, the normalization
$F(x_0)=0$ and $F'(x_0)>0$ real gives

$$
F'(x_0)=\frac{1}{R(x_0)},\qquad F''(x_0)=(u'(x_0)-iv(x_0))F'(x_0).
$$

## Depends on

- [Plane domain](../univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Open unit disc](unit-disk.md)
- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md)
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md)
- [The Wirtinger derivative with respect to $\bar z$](../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md), with the opposite sign of $i$ for $\partial_z$

## Proof depends on

- [Riemann mapping theorem](riemann-mapping-normalized.md)
- [An injective holomorphic map is biholomorphic onto its image](../injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md)
- [An injective holomorphic map has nonvanishing derivative](../injective-holomorphic-maps/deriv-ne-zero-of-inj-on.md)
- [The derivative of the inverse of an injective holomorphic map](../injective-holomorphic-maps/has-deriv-at-inv-fun-on.md)
- [Schwarz lemma](../schwarz-pick-lemma/schwarz-lemma.md)
- [Rigidity in the Schwarz lemma](../schwarz-pick-lemma/equality-in-schwarz-lemma.md)
- [Values, derivatives and inverse of the disc map sending a point to zero](../schwarz-pick-lemma/values-derivatives-and-inverse-of-the-disc-map-sending-a-to-zero.md)
- [Holomorphic maps are analytic](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)

## Expansion

Distinguish the conformal radius at a point from its formula in an arbitrary disc coordinate.
For a nonzero disc parameter the change of coordinate differs from a
[Blaschke factor](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)
by a rotation. At parameter zero use the identity. Separate the two differential identities
for $U$ from the determination of the normalized derivatives at $x_0$.

## Sources

- The radius identities and recovery of the Schwarzian and normalized derivatives are derived
  here. The linked definitions fix the disc and differentiation conventions.
