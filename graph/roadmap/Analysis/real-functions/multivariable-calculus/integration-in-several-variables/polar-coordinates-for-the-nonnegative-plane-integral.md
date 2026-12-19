# Polar coordinates for the nonnegative plane integral

Let $f:\mathbb R\times\mathbb R\to[0,\infty]$ be any function. With planar Lebesgue measure on both sides,

$$
\int_{(0,\infty)\times(-\pi,\pi)}^{\!-}
 r\,f(r\cos\theta,r\sin\theta)\,d(r,\theta)
=\int_{\mathbb R\times\mathbb R}^{\!-} f(x,y)\,d(x,y).
$$

Both signs of integration denote lower Lebesgue integrals, defined by taking the supremum over nonnegative measurable simple functions below the integrand. No measurability or finiteness assumption on $f$ is required.

## Sources

- Mathlib, [`lintegral_comp_polarCoord_symm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/PolarCoord.lean#L156-L158 "lintegral_comp_polarCoord_symm"), with the [inverse map and target](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/PolarCoord.lean#L35-L39).
