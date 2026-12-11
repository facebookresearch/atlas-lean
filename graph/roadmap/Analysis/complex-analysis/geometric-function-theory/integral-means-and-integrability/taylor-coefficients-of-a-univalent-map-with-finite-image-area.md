# Taylor coefficients of an injective disc map with finite image area

Let $D=\{z\in\mathbb C:|z|<1\}$ and let $g:D\to\mathbb C$ be injective and holomorphic, with Taylor expansion $g(z)=\sum_{n=0}^{\infty}a_n z^n$. Its image area is given by the radial limit

$$
\operatorname{area}(g(D))=\lim_{\rho\uparrow1}\pi\sum_{n=1}^{\infty}n\,|a_n|^2\rho^{2n}.
$$

If this area is finite, then $\sum_{n=1}^{\infty}n\,|a_n|^2<\infty$.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): only injectivity on the indicated domain is required.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take $\mathbb C$ as the scalar field.
- [Taylor coefficients at the origin](../robertson-s-conjecture-on-odd-univalent-function/hayman-odd-sqrt-coeff.md)
- [Planar area](../../../../Geometry/discrete-geometry/packings-and-coverings/lebesgue-s-universal-covering-problem/planar-area.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the complex norm is the modulus.
- [Convergence of a series in order](../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md): the partial sums must have a finite real limit.

## Proof depends on

- [Area of the image of an open subset of the unit disc](area-of-the-image-of-an-open-subset-of-the-disc.md): applied to the whole open unit disc.
- [Weierstrass convergence theorem for derivatives](../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): applied to the partial sums on compact subdiscs.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): uniform convergence on each circle strictly inside the disc.
- [Integral of a Fourier character](../../../harmonic-analysis/fourier-series/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md): the character integral is normalized on the circle; for ordinary angular measure on a full turn, the diagonal terms contribute $2\pi$ and the others vanish.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): apply it with counting measure to the nonnegative weighted coefficients as the radius increases to one.

## Expansion

Attach the polar-coordinate area formula on the disc and the termwise angular integration of the squared Taylor expansion on interior circles used in Ash–Novinger’s calculation on pp. 25–26.

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 5, §5.3, Theorem 5.3.10, p. 26, with the calculation from equation (1) on p. 25 to the theorem on p. 26. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003090304id_/https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf).

## Related topics

- [The Dirichlet space](../../analytic-function-spaces/dirichlet-space/dirichlet-space.md)
