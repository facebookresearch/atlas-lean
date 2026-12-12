# The divided-difference kernel for the Weierstrass remainder

Let $f(z',w)$ be holomorphic near $0$ in $\mathbb C^{n-1}\times\mathbb C$, and let $P(z',w)$ be a Weierstrass polynomial of degree $k\ge1$ in $w$: it is monic and its lower coefficients are holomorphic in $z'$ and vanish at $z'=0$. Choose a sufficiently small product neighborhood $V'\times D$ of $0$, with $D$ a disc centered at zero, so that $f$ and $P$ are defined near $V'\times\overline D$ and $P$ has no zeros on $V'\times\partial D$.

For $(z',w)\in V'\times D$, integrate counterclockwise around the boundary circle. The quotient $q$ and polynomial remainder $r$ in $f=qP+r$ are given by

$$q(z',w)=\frac{1}{2\pi i}\oint_{\partial D}\frac{f(z',\zeta)}{P(z',\zeta)(\zeta-w)}\,d\zeta,$$

$$r(z',w)=\frac{1}{2\pi i}\oint_{\partial D}\frac{f(z',\zeta)}{P(z',\zeta)}\,\frac{P(z',\zeta)-P(z',w)}{\zeta-w}\,d\zeta.$$

The function $q$ is holomorphic and $r$ is a polynomial in $w$ of degree at most $k-1$ with holomorphic coefficients on $V'$. The formula for $q$ does not require $P$ to divide $f$.

## Depends on

- [Is Weierstrass Polynomial](../weierstrass-preparation-theorem/is-weierstrass-polynomial.md): the last coordinate is the polynomial variable.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): polynomial degree in the last coordinate allows the coefficients to be functions of the remaining coordinates.
- [Cauchy-type integral of a continuous density](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the quotient uses the boundary density $f(z',\zeta)/P(z',\zeta)$ on the counterclockwise circle, with normalization $1/(2\pi i)$.

## Proof depends on

- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md): at fixed $z'$, subtract the value $f(z',w)$ from the numerator of its Cauchy kernel to obtain a holomorphic divided difference in $\zeta$.
- [Circle integrals of functions with simple poles](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): the Cauchy integral for $f$ on each slice therefore gives $f(z',w)$. Subtracting $P(z',w)q(z',w)$ from it gives the second integral, without any division by $P(z',w)$.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): for each positive exponent $j$, $(\zeta^j-w^j)/(\zeta-w)=\sum_{s=0}^{j-1}\zeta^{j-1-s}w^s$. Apply this to each term of $P$ and integrate the resulting finite sum coefficient by coefficient. Some coefficients may vanish.
- [Holomorphic functions of several variables are continuously differentiable](../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-one-of-differentiable-on-pi.md): $f$ and the coefficients of $P$ are continuously differentiable. With $\zeta=\gamma(\theta)$ on the circle, the resulting integrands, including $\gamma'(\theta)$, are jointly real $C^1$ locally in the parameters and along the whole angular interval.
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): parametrize the circle by its angle. Near each interior evaluation point the boundary denominators stay away from zero, so the integrands and their parameter derivatives are continuous there. Differentiation under the integral gives a complex-linear parameter derivative for the quotient and for each coefficient of the remainder.
- [Weierstrass division theorem, uniqueness](weierstrass-division-unique.md): the identity and strict degree bound identify the two functions with the division quotient and remainder.

## Related topics

- [Taylor's theorem with Cauchy integral remainder](../../cauchy-theory/contour-integrals-and-antiderivatives/exists-taylor-remainder-circle-integral.md): for division in one variable by a power, the low-degree polynomial is the Taylor polynomial.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=175), v4.5 (December 9, 2026), §6.2, Theorem 6.2.5 and its proof, printed p. 175: the circle formulas for the quotient and remainder and the degree bound after cancellation. The uniqueness proof is posed as an exercise in Exercise 6.2.10, p. 176.
