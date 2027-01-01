# Nonnegative polar integration on the complex plane

Let $f:\mathbb C\to[0,\infty]$ be any function. Write $dA$ for planar Lebesgue measure and $dm$ for product Lebesgue measure on $\mathbb R\times\mathbb R$. With angles in radians,

$$
\int_{(0,\infty)\times(-\pi,\pi)} s\,f\bigl(s(\cos\theta+i\sin\theta)\bigr)\,dm(s,\theta)
=\int_{\mathbb C}f(z)\,dA(z).
$$

Both sides are lower Lebesgue integrals: the integral is the supremum of the integrals of nonnegative measurable simple functions below the integrand. No measurability or finiteness assumption on $f$ is required.

Under the identification $(x,y)\mapsto x+iy$, the same formula holds on $\mathbb R\times\mathbb R$, with $f(s\cos\theta,s\sin\theta)$ in the integrand. This is the real-pair form `lintegral_comp_polarCoord_symm`.

## Sources

- Mathlib, [`Complex.lintegral_comp_polarCoord_symm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/PolarCoord.lean#L214 "Complex.lintegral_comp_polarCoord_symm").
- Mathlib, [`lintegral_comp_polarCoord_symm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/PolarCoord.lean#L156-L158 "lintegral_comp_polarCoord_symm"), with the [inverse map and target](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/PolarCoord.lean#L35-L39).
