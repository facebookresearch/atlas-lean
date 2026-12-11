# Taylor coefficients of an injective disc map with finite image area

Suppose $g(z)=\sum_{n\ge0} a_n z^n$ is holomorphic and injective on the open unit disc $D$ and $g(D)$ has finite planar area. Use normalized planar area $dA=dx\,dy/\pi$. Then

$$\sum_{n=1}^{\infty}n|a_n|^2=\int_D |g'(z)|^2\,dA(z)=A(g(D))<\infty.$$

No multiplicity factor is needed for the image because the map is one-to-one. Finiteness of the area does not require boundedness of the image.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): only injectivity on the indicated domain is required.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take $\mathbb C$ as the scalar field.
- [Taylor coefficients at the origin](../robertson-s-conjecture-on-odd-univalent-function/hayman-odd-sqrt-coeff.md)
- [Planar area](../../../../Geometry/discrete-geometry/packings-and-coverings/lebesgue-s-universal-covering-problem/planar-area.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the complex norm is the modulus.
- [Convergence of a series in order](../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md): the partial sums must have a finite real limit.

## Proof depends on

- [Area of the image of an open subset of the unit disc](area-of-the-image-of-an-open-subset-of-the-disc.md): use the identity on the entire disc with normalized area on both sides.
- [Integral of a Fourier character](../../../harmonic-analysis/fourier-series/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md): the coefficient calculation uses orthogonality of the angular Fourier modes.

## Expansion

Attach the Fourier-coefficient calculation for the Dirichlet seminorm in §2.1, equation (2) of the survey.

## Sources

- Nicola Arcozzi, Richard Rochberg, Eric T. Sawyer and Brett D. Wick, [*The Dirichlet Space: A Survey*](https://www.dm.unibo.it/~arcozzi/rafrot_nyjm.pdf#page=3), author-hosted manuscript, §2.1, equations (1), (2) and (4), printed pp. 2–3, and the finite-area conformal-map example continuing onto p. 4. Equation (4) counts area with multiplicities, so for a univalent map it is area counted once.

## Related topics

- [The Dirichlet space](../../analytic-function-spaces/dirichlet-space/dirichlet-space.md)
