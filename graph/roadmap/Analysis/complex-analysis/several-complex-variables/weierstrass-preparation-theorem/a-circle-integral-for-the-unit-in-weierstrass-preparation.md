# A circle integral for the unit in Weierstrass preparation

Let $f$ be holomorphic near the origin in $\mathbb C^{n-1}\times\mathbb C$, and suppose $w\mapsto f(0,w)$ has a zero of finite order $k\ge1$ at $0$. Take the preparation polydisc $V'\times D$, where $V'$ is an open polydisc about $0$ in $\mathbb C^{n-1}$ and $D$ is an open disc about $0$ with $f(0,w)\ne0$ for every $w\in\overline D\setminus\{0\}$, with $V'\times\overline D$ inside the domain of $f$ and $f$ nonzero on $V'\times\partial D$. Then each slice $f(z',\cdot)$, $z'\in V'$, has exactly $k$ zeros in $D$, counted with multiplicity. For each $z'\in V'$, let $P(z',w)$ be the monic degree-$k$ polynomial whose roots are exactly the zeros of $f(z',\cdot)$ in $D$, with their multiplicities; its coefficients are holomorphic on $V'$.

The nowhere-zero holomorphic factor $u$ in $f=uP$ is given, for all $(z',w)\in V'\times D$, by

$$u(z',w)=\frac{1}{2\pi i}\oint_{\partial D}\frac{f(z',\zeta)}{P(z',\zeta)(\zeta-w)}\,d\zeta,$$

where the circle is oriented counterclockwise. The integral gives the value of $u$ even when $P(z',w)=0$: the polynomial in the integrand is evaluated on the boundary, not at $w$.

## Depends on

- [Is Weierstrass Polynomial](is-weierstrass-polynomial.md): the prepared polynomial is in the last coordinate, with holomorphic coefficients in the others.
- [Multiplicity of a root of $f = w$](../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): the root multiplicities are those of the one-variable slices.
- [Cauchy-type integral of a continuous density](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): for fixed $z'$, the density on the positively oriented circle is $f(z',\zeta)/P(z',\zeta)$; the displayed formula uses the normalization $1/(2\pi i)$.

## Proof depends on

- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md): on a fixed slice at a common root $b$ of order $m$, divide both numerator and denominator by $(w-b)^m$. Their Taylor series start in degree $m$, so the resulting holomorphic factors have nonzero values at $b$. Their quotient removes the apparent singularity without introducing a zero.
- [Regularity of operator inversion at an isomorphism](../../../calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md): a nonzero holomorphic scalar factor has holomorphic reciprocal: invert the operator of multiplication on $\mathbb C$ and evaluate at $1$.
- [Circle integrals of functions with simple poles](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): write $h$ for the extended slice quotient. The integrand $h(\zeta)/(\zeta-w)$ has simple-pole coefficient $h(w)$, since $(h(\zeta)-h(w))/(\zeta-w)$ is a holomorphic divided difference. Thus the normalized integral equals $h(w)$.
- [Holomorphic functions of several variables are continuously differentiable](../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-one-of-differentiable-on-pi.md): after parametrizing the circle by $\gamma(\theta)$, the integrand including $\gamma'(\theta)$ is jointly real $C^1$ in $(z',w,\theta)$ locally around the parameter point and along the whole circle. Here $f$ and the coefficients of $P$ are holomorphic, and neither denominator vanishes there.
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): parametrize the circle by its angle. Near any fixed $(z',w)$ the denominators stay uniformly away from zero on the compact circle. The real parameter derivative passes under the integral and is complex-linear, since the integrand is holomorphic in $(z',w)$. This proves joint holomorphy.

## Related topics

- [Weierstrass preparation theorem, existence](exists-weierstrass-preparation.md): the existence of a unit factor does not specify its values by a boundary integral.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=172), v4.5 (December 9, 2026), §6.2, proof of Theorem 6.2.3: the zero-free boundary and slice multiplicities on pp. 170–171, and the contour formula for the unit in the last paragraph of the proof on p. 172.
