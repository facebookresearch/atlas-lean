# Contour moments of the zeros of a holomorphic slice

Let $f$ be holomorphic on a neighborhood of $V'\times\overline D$, where $V'$ is an open polydisc of parameters and $D$ a disc in the last coordinate. Suppose $f$ is nonzero on $V'\times\partial D$ and each slice has $k\ge1$ zeros in $D$, counted with multiplicity. For each $z'$ list them in any order as $\alpha_1(z'),\ldots,\alpha_k(z')$. For $1\le m\le k$, the function

$$s_m(z')=\sum_{j=1}^k\alpha_j(z')^m=\frac{1}{2\pi i}\int_{\partial D}\xi^m\frac{\partial_w f(z',\xi)}{f(z',\xi)}\,d\xi$$

is holomorphic on $V'$. The boundary integral uses the counterclockwise orientation. Consequently the coefficients of $\prod_{j=1}^k(w-\alpha_j(z'))$ are holomorphic. This does not require holomorphic or continuous labels for the individual roots.

## Depends on

- [Geometrically distinct zeros on a vertical slice](zeros-on-a-vertical-slice.md)
- [Open unit disc](../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): $D=a+r\mathbb D$ with $r>0$; a polydisc is a Cartesian product of such discs.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Circle integrals of functions with simple poles](../../../cauchy-theory/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): the one-variable residue formula sums the simple principal parts of the weighted logarithmic derivative, with residues equal to multiplicity times the weight.
- [Newton's identities for absolutely summable sequences](../../../../sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md): pad the finite root list with zeros: Newton’s identities recover the elementary symmetric functions from the power sums.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): parametrize the fixed circle and work near one parameter; on a compact parameter neighborhood times the circle the denominator stays away from zero and the parameter derivative is bounded.

## Expansion

Attach the local residue calculation in the weighted argument principle (Theorem B.25, p. 212) and holomorphic parameter differentiation under the zero-free contour (p. 172).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.2, proof of Theorem 6.2.3 on pp. 171–172 and Example 6.2.4, p. 172; Appendix B, Theorem B.25 (weighted formula), p. 212.
