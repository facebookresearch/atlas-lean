# Affine comparison of finite-interval and native path integrals

For a<b and finite-piece γ:[a,b]→C, let p(u)=γ(a+(b-a)u) on the unit interval. Then p is a native piecewiseC1 path. For every continuous real1-form ω on the trace into complex Banach F, its native real curveIntegral along p equals I_γ(ω). In particular, for continuous h the native complex1-form curveIntegral of z↦(v↦v h(z)) equals integral_γ h. Thus these integrals are independent of the chosen subdivision for fixed γ. If γ is closed, p is closed, and for every pole w outside γ([a,b]) their winding coefficients coincide. For a=b use the constant path, and the same coefficient statement only for w≠γ(a).

## Proof sketch

Affine rescaling sends the chosen subdivision to native unit-interval pieces. Unfold the actual native curveIntegral using its ordinary-derivative theorem. On each open piece the native global derivative integrand agrees with the continuous piece representative. Native open-piece integrability congruence first transfers interval integrability to that global integrand; only then split its integral by the native adjacent-interval sum. On each open piece the global path derivative equals(b-a) times the derivative of the corresponding clamped γ piece; native open-piece congruence discards only the endpoint null sets. The affine-scaling integral theorem gives I_γ(ω). For ω_h use the explicit real/complex scalar-action dictionary. Because the normalized path depends only on γ, the value is independent of the subdivision. Finally apply the equality to reciprocal functions with an explicitly off-trace pole for winding coefficients.

## Depends on

- [Complex curves on a finite interval with finitely many C1 pieces](finite-piece-complex-curve.md)
- [The native finite subdivision predicate for a path](native-piecewise-c-one-path.md)
- [The native winding number of a closed path](native-closed-path-winding-number.md)
- [The finite-piece integral of a real1-form](finite-piece-real-one-form-integral.md)

## Proof depends on

- [Affine scaling of an oriented interval integral](../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/affine-scaling-of-an-interval-integral.md)
- [The native curve integral equals its ordinary derivative integral](../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/native-curve-integral-ordinary-derivative.md)
- [A complex vector function defines the corresponding real1-form integral](complex-function-one-form-integral-dictionary.md)
- [The native sum of adjacent interval integrals](../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/native-sum-of-adjacent-interval-integrals.md)
- [Interval integrals agree for functions equal on the open piece](../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/native-interval-integral-open-piece-congruence.md)
- [Interval integrability is invariant under equality on the open piece](../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/native-interval-integrability-open-piece-congruence.md)

## Sources

- Roland Schnaubelt, Spectral Theory, Karlsruhe Institute of Technology summer2025 lecture notes, dated30 July2025 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/st-skript.pdf), §5.1, Banach curve integrals and scalarization, equations(5.1)–(5.2), printed p.109.
- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean), curveIntegral definition, Path.extend/within derivative and curveIntegral_eq_intervalIntegral_deriv, full proof, lines104–158.
