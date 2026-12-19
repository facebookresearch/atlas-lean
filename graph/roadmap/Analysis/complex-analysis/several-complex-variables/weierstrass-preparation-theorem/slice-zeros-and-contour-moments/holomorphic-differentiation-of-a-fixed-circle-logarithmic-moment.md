# Holomorphic differentiation of a fixed-circle logarithmic moment

**Lemma (Lebl, proof of Theorem 6.2.3, p. 172).** Let $V'\subset\mathbb C^n$ be an open polydisc, let $D\subset\mathbb C$ be a disc, and let $f$ be holomorphic on a neighborhood of $V'\times\overline D$ and nonzero on $V'\times\partial D$. For a fixed positive integer $m$, define

$$
I_m(z')=\frac{1}{2\pi i}\int_{\partial D}\xi^m\frac{\partial_w f(z',\xi)}{f(z',\xi)}\,d\xi,
$$

where $\partial D$ is oriented counterclockwise and $\partial_w$ differentiates in the last variable. Then $I_m$ is holomorphic on $V'$.

To differentiate, fix a parameter and take a smaller closed polydisc around it inside $V'$. On its product with the circle, $|f|$ has a positive minimum. After parametrizing the circle, the integrand and its real parameter derivatives are continuous and bounded there, so $I_m$ is continuously differentiable and the derivatives pass under the integral. For each parameter coordinate $z'_j$, the conjugate derivative of the integrand vanishes because its numerator and its nonvanishing denominator are holomorphic in that coordinate. Thus $\partial_{\overline{z'_j}} I_m=0$ for every $j$, which proves holomorphy.

## Depends on

- [Open unit disc](../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): a disc is a translate and positive rescaling of the unit disc, and a polydisc is a product of discs.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the fixed circle and the local bound on the parameter derivatives justify differentiation under the integral.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, proof of Theorem 6.2.3, p. 172](https://www.jirka.org/scv/scv.pdf#page=172), proves holomorphy of the contour moments by moving the conjugate parameter derivatives under the integral.
