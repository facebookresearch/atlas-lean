# Integration in planar polar coordinates

For any function $f$ from the real plane to a real normed space, its Lebesgue integral equals the integral of $r\cdot f(r\cos θ,r\sin θ)$ on $(0,∞)×(-π,π)$ with respect to product Lebesgue measure. The integrals use Mathlib’s Bochner convention, including zero for nonintegrable functions. Here $r$ and $\theta$ are respectively radius and angle (in radians). The dot is real scalar multiplication; as for any Mathlib Bochner integral, the value is also zero if the target is incomplete.

## Idea

At radius $r$, an angular increment sweeps an arc of length proportional to $r$. Omitting an angular endpoint removes a ray of planar measure zero.

## Statements

- [The radial factor in the plane integral](the-radial-factor-in-the-plane-integral.md) (`integral_comp_polarCoord_symm`)
- [Nonnegative polar integration on the complex plane](nonnegative-polar-integration-on-the-complex-plane.md), for lower integrals with values in $[0,\infty]$ (`Complex.lintegral_comp_polarCoord_symm`).
