# Integral det2 velocity eq two pi

Turning tangents theorem in curvature form, for curves of length `2π`. Let `r : ℝ → ℝ²` be of
class `C²`, `2π`-periodic and injective on `[0, 2π)`, with `‖r'(t)‖ = 1` for all `t` (so its length
over a period is `2π`) and positive signed area `½∫₀^{2π} det(r(t), r'(t)) dt > 0`, where
`det(u, v) = u₀ v₁ - u₁ v₀` (these are the hypotheses `IsPositiveSimpleClosedUnitSpeedCurve` of
`hopf_umlaufsatz`, together with `C²` regularity). Then its signed curvature integrates to `2π`
over one period: `∫₀^{2π} det(r'(t), r''(t)) dt = 2π`.
