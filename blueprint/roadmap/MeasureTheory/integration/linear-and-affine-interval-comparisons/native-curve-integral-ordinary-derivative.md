# The native curve integral equals its ordinary derivative integral

For RCLike k, normed k-spaces E,F with the compatible real scalar structures, a k-linear1-form ω:E→(E→L[k]F) and path p from a to b, the native curveIntegral equals integral_0^1 ω(Path.extend p(t))(deriv(Path.extend p)(t))dt. No completeness premise is added; both sides use the native total integral.

## Sources

- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean), curveIntegral_eq_intervalIntegral_deriv, full signature/proof, lines148–158; standing RCLike and real scalar structures.
