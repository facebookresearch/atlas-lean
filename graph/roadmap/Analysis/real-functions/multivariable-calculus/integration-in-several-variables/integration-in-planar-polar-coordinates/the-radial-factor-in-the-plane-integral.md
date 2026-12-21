# The radial factor in the plane integral

For any function $f$ from the real plane to a real normed space, its Lebesgue integral equals the integral of $r\cdot f(r\cos θ,r\sin θ)$ on $(0,∞)×(-π,π)$ with respect to product Lebesgue measure. The integrals use Mathlib’s Bochner convention, including zero for nonintegrable functions. Here $r$ and $\theta$ are respectively radius and angle (in radians). The dot is real scalar multiplication; as for any Mathlib Bochner integral, the value is also zero if the target is incomplete.

Source: Mathlib, [`integral_comp_polarCoord_symm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/PolarCoord.lean#L138 "integral_comp_polarCoord_symm").
