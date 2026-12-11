# Taylor coefficients of an injective disc map with finite image area

Let $D=\{z\in\mathbb C:|z|<1\}$ and suppose $g:D\to\mathbb C$ is injective and complex differentiable at every point. Write $a_n$ for its $n$th Taylor coefficient at zero. If $g(D)$ has finite planar area, then

$$
\sum_{n=1}^{\infty} n\,|a_n|^2<\infty.
$$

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
- [Integral of a Fourier character](../../../harmonic-analysis/fourier-series/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md): only equal angular frequencies survive the integration.

## Expansion

Attach the polar-coordinate integration of the angular mean square, including integration term by term on interior circles and the radial limit in the proof of Theorem 5.3.10 (pp. 25–26).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 5, §5.3, Theorem 5.3.10, p. 26, with the calculation from equation (1) on p. 25 to the theorem on p. 26. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003090304id_/https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf).

## Related topics

- [The Dirichlet space](../../analytic-function-spaces/dirichlet-space/dirichlet-space.md)
