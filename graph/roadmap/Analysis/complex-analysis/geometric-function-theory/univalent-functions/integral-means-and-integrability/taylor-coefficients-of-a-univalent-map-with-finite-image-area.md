# Taylor coefficients of an injective disc map with finite image area

Suppose $g(z)=\sum_{n\ge0} a_n z^n$ is holomorphic and injective on the open unit disc $D$ and $g(D)$ has finite planar area. Write $A(E)=\operatorname{area}(E)/\pi$ and $dA=dx\,dy/\pi$, where $\operatorname{area}$ is ordinary planar Lebesgue measure. Then

$$\sum_{n=1}^{\infty}n|a_n|^2=\int_D |g'(z)|^2\,dA(z)=A(g(D))<\infty.$$

No multiplicity factor is needed for the image because the map is one-to-one. Finiteness of the area does not require boundedness of the image.

## Depends on

- [Open unit disc](../../riemann-mapping-theorem/unit-disk.md)
- [Bijective function](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): only injectivity on the indicated domain is required.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take $\mathbb C$ as the scalar field.
- [Taylor coefficients at the origin](../robertson-s-conjecture-on-odd-univalent-function/hayman-odd-sqrt-coeff.md)
- [Planar area](../../../../../Geometry/discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/planar-area.md)
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the complex norm is the modulus.
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): the partial sums must have a finite real limit.

## Proof depends on

- [Area of the image of an open subset of the unit disc](area-of-the-image-of-an-open-subset-of-the-disc.md): use the identity on the entire disc with normalized area on both sides.
- [Weierstrass convergence theorem for derivatives](../../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): differentiate the Taylor partial sums on each compact subdisc. On the circle of radius $0<r<1$, the coefficient of frequency $n-1$ in $g'(re^{it})$ is $na_n r^{n-1}$ for $n\ge1$.
- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): with normalized angular measure, the mean square of this derivative is $\sum_{n\ge1} n^2|a_n|^2r^{2n-2}$.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): polar coordinates on the slit disc have Jacobian $r$; the omitted radius is area-null. In normalized area the radial weight paired with normalized angular measure is $2r\,dr$.
- [Monotone convergence theorem with suprema](../../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): integrate the increasing partial sums of the nonnegative series. The [Derivatives and integrals of power laws](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md) give $2\int_0^1r^{2n-1}\,dr=1/n$, leaving the weight $n$.

## Sources

- Nicola Arcozzi, Richard Rochberg, Eric T. Sawyer and Brett D. Wick, [*The Dirichlet Space: A Survey*](https://www.dm.unibo.it/~arcozzi/rafrot_nyjm.pdf#page=3), author-hosted manuscript, §2.1, equations (1), (2) and (4), printed pp. 2–3, and the finite-area conformal-map example continuing onto p. 4. Equation (4) counts area with multiplicities, so for a univalent map it is area counted once.

## Related topics

- [The Dirichlet space](../../../analytic-function-spaces/dirichlet-space/dirichlet-space.md)
