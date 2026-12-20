# Total order of a holomorphic germ from its partial derivatives

Let $f$ be holomorphic near $p\in\mathbb C^n$. Write its Taylor expansion about $p$ as $f(p+h)=\sum_{j\ge0}P_j(h)$, where $P_j$ is homogeneous of total degree $j$. The order $\operatorname{ord}_p f$ is the least $j$ for which $P_j$ is not the zero polynomial, or $\infty$ if the germ is zero.

For $k\in\mathbb N_0$, the equality $\operatorname{ord}_p f=k$ holds exactly when all holomorphic partial derivatives $\partial^\alpha f(p)$ with $|\alpha|<k$ vanish and at least one with $|\alpha|=k$ does not. Here $|\alpha|=\alpha_1+\cdots+\alpha_n$, and the derivative of order zero is $f(p)$.

## Depends on

- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): the germ is zero when the function vanishes on some neighborhood of the point.
- [Taylor Homogeneous Part](../rings-of-convergent-power-series/taylor-homogeneous-part.md): translate the center to the origin and group Taylor monomials by their total degree.
- [Taylor Coeff](../rings-of-convergent-power-series/taylor-coeff.md): the multi-index records the number of differentiations in each coordinate.

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](analytic-on-nhd-of-differentiable-on.md): the translated function $g(h)=f(p+h)$ is holomorphic near $0$, hence analytic there, as required by the Taylor expansion below.
- [Eventually has Sum taylor Coeff](../rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): near zero, $g$ is the sum of its homogeneous Taylor parts. Lebl’s coefficient formula (Proposition 1.2.2, p. 22) identifies the coefficient of $h^\alpha$ with $\partial^\alpha f(p)/\alpha!$, where $\alpha!=\prod_i\alpha_i!$. Distinct monomials have independent coefficients and $\alpha!\ne0$, so $P_j=0$ exactly when all derivatives of total order $j$ vanish.
- [Taylor Map injective](../rings-of-convergent-power-series/taylor-map-injective.md): if every homogeneous part is zero then the germ is zero, not just its value at the center.

## Related topics

- [Is Regular In Z1](../weierstrass-division-theorem/is-regular-in-z1.md): regularity in a fixed coordinate tests the restriction to its axis; total order uses all multi-indices of that degree.
- [Order of vanishing at a point](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/order-at.md): the polynomial notion uses total degree after translation; here the Taylor expansion may be infinite but converges near the point.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=169), v4.5 (December 9, 2026), §6.2, Definition 6.2.1 and the paragraph immediately following it, printed p. 169; [§1.2, Proposition 1.2.2, p. 22](https://www.jirka.org/scv/scv.pdf#page=22), for the coefficient–derivative formula.
- Pinned Mathlib has the [formal multivariate coefficient criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Order.lean#L471-L478) and the [one-variable analytic derivative test](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L497-L502).
