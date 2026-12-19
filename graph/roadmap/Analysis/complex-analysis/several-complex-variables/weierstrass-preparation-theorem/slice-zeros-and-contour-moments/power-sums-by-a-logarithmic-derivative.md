# Contour moments of the zeros of a holomorphic slice

Let $f$ be holomorphic on a neighborhood of $V'\times\overline D$, where $V'$ is an open polydisc of parameters and $D$ a disc in the last coordinate. Suppose $f$ is nonzero on $V'\times\partial D$ and each slice has $k\ge1$ zeros in $D$, counted with multiplicity. For each $z'$ list them in any order as $\alpha_1(z'),\ldots,\alpha_k(z')$. For $1\le m\le k$, the function

$$s_m(z')=\sum_{j=1}^k\alpha_j(z')^m=\frac{1}{2\pi i}\int_{\partial D}\xi^m\frac{\partial_w f(z',\xi)}{f(z',\xi)}\,d\xi$$

is holomorphic on $V'$. The boundary integral uses the counterclockwise orientation. Consequently the coefficients of $\prod_{j=1}^k(w-\alpha_j(z'))$ are holomorphic. This does not require holomorphic or continuous labels for the individual roots.

## Depends on

- [Geometrically distinct zeros on a vertical slice](zeros-on-a-vertical-slice.md)
- [Open unit disc](../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): $D=a+r\mathbb D$ with $r>0$; a polydisc is a Cartesian product of such discs.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Circle integrals of functions with simple poles](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): the one-variable residue formula sums the simple principal parts of the weighted logarithmic derivative, with residues equal to multiplicity times the weight.
- [Newton's identities for absolutely summable sequences](../../../../sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md): pad the finite root list with zeros: Newton’s identities recover the elementary symmetric functions from the power sums.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): parametrize the fixed circle and work near one parameter; on a compact parameter neighborhood times the circle the denominator stays away from zero and the parameter derivative is bounded.
- [Residue of a holomorphically weighted logarithmic derivative](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/residue-of-a-weighted-logarithmic-derivative.md): each distinct zero contributes its multiplicity times its power, even when the weight cancels the pole.
- [Holomorphic differentiation of a fixed-circle logarithmic moment](holomorphic-differentiation-of-a-fixed-circle-logarithmic-moment.md): the fixed-circle integral is holomorphic in the parameters without any regularity assumption on the root labels.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, Appendix B, Theorem B.25, p. 212](https://www.jirka.org/scv/scv.pdf#page=212), gives the weighted contour formula. The [proof of Theorem 6.2.3, pp. 171–172](https://www.jirka.org/scv/scv.pdf#page=171), applies it to power sums, differentiates under the contour and obtains holomorphic coefficients in the preparation setting. This page uses that argument on the stated fixed contour; it does not assume the central zeros coincide. The Newton identities are invoked on p. 171 and their verification is posed as an exercise in [Exercise 6.2.1, p. 173](https://www.jirka.org/scv/scv.pdf#page=173). Example 6.2.4, p. 172, shows why continuous root labels are not needed.
