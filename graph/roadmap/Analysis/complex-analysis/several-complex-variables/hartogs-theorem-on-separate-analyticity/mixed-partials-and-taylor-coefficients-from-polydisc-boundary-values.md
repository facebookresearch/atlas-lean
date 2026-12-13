# Mixed partials and Taylor coefficients from polydisc boundary values

Let $D=\prod_{j=1}^n\{|z_j-a_j|<\rho_j\}$ with $\rho_j>0$. Suppose $f:\overline D\to\mathbb C$ is continuous and is holomorphic on $D$. Let $T$ be the product of its boundary circles, each oriented counterclockwise, in coordinate order. For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)$ of nonnegative integers, write $\partial^\alpha$ for the mixed holomorphic partial derivative and $\alpha!=\prod_j\alpha_j!$. At every $z\in D$,

$$\partial^\alpha f(z)=\frac{\alpha!}{(2\pi i)^n}\int_T \frac{f(\zeta)\,d\zeta_1\wedge\cdots\wedge d\zeta_n}{\prod_{j=1}^n(\zeta_j-z_j)^{\alpha_j+1}}.$$

If $c_\alpha$ is the coefficient of $(z-a)^\alpha=\prod_j(z_j-a_j)^{\alpha_j}$ in the Taylor expansion about $a$, then

$$c_\alpha=\frac{\partial^\alpha f(a)}{\alpha!},\qquad |c_\alpha|\le\frac{\max_{\zeta\in T}|f(\zeta)|}{\prod_j\rho_j^{\alpha_j}}.$$

The coefficient is determined by the germ at $a$; changing the radii does not change it.

## Depends on

- [Taylor Coeff](../rings-of-convergent-power-series/taylor-coeff.md): translate the center to the origin. Each entry of the multi-index counts differentiations in its coordinate.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the polydisc uses one open complex disc per coordinate, with its own radius.
- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/orientations-of-manifolds/coordinate-wedge.md): the ordered complex differential on the torus is the product of the positively oriented coordinate differentials.
- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): two representatives define the same germ if they agree on a neighborhood of the center.

## Proof depends on

- [Circle integrals of functions with simple poles](../../cauchy-theory/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): for the undifferentiated formula on strictly smaller concentric circles apply one-variable Cauchy successively, holding all other coordinates fixed in the open polydisc. The residue of $h(\zeta)/(\zeta-z_j)$ for each slice is $h(z_j)$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): on each smaller torus, parametrize the circles in coordinate order. The resulting integrand, including the circle velocities, is continuous on the compact angular cube, hence absolutely integrable. Fubini identifies the successive one-variable Cauchy integrals with the product integral to which the boundary limit is applied.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): take the inner radii to the boundary radii in angular coordinates. For a fixed interior point all denominators stay away from zero, the data and circle velocities are bounded, and continuity gives pointwise convergence on the finite angular cube.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on a small neighborhood of each interior $z$ the same positive separation bounds every fixed-order kernel derivative. Differentiating $\alpha_j$ times in $z_j$ contributes $\alpha_j!$ and raises that denominator power to $\alpha_j+1$.
- [Iterated FDeriv apply diag eq sum taylor Coeff](../rings-of-convergent-power-series/iterated-fderiv-apply-diag-eq-sum-taylor.md): after translation, the degree-$k$ homogeneous Taylor term is $D^k f(a)[h,\ldots,h]/k!$. For $k=\sum_j\alpha_j$, its $(h^\alpha)$ coefficient receives $k!/\alpha!$ identical mixed partials from the symmetric derivative.
- [ML estimate for contour integrals](../../cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md): at $z=a$, each denominator has fixed modulus $\rho_j^{\alpha_j+1}$. Bounding the iterated integral multiplies by each circumference $2\pi\rho_j$, leaving $\prod_j\rho_j^{-\alpha_j}$ after normalization.

## Related topics

- [Cauchy's estimate for Taylor coefficients](norm-cauchy-coefficient-le.md): the one-variable coefficient estimate for an entire function does not compute mixed partials throughout a polydisc.
- [Cauchy estimates on a polydisc, for mixed derivatives](../holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-le-of-polydis.md): the bound on a multilinear derivative in arbitrary directions is not this coefficient identity with its multi-index factorial and individual radii.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=22), v4.5 (December 9, 2026), §1.2, Proposition 1.2.2 and proof, printed pp. 22–23. The coefficient convention is equation (1.3), p. 20. The proof differentiates the [polydisc Cauchy integral, Theorem 1.1.4, p. 16](https://www.jirka.org/scv/scv.pdf#page=16).
- Pinned Mathlib: [one-variable derivative formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/CauchyIntegral.lean#L1013-L1021) and [norm bound for a torus integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L173-L183).
