# Two Chart Integral Model

The scheme glued from chart rings inside `F` at `j ≠ 0`: `Spec` of the integral closures of
`R[j]` and `R[j⁻¹]` in `F`, glued along `Spec` of the integral closure of `R[j, j⁻¹]`, which is an
open subscheme of both. These hypotheses do not make its function field `F`: for `R = ℚ`,
`F = ℚ(t)` and `j = 1` all three chart rings are `ℚ`, so the glued scheme is `Spec ℚ`. Over a field
`K`, it is `AlgebraicCurve.CurveModel.glued K j` (`twoChartIntegralModel_eq_glued`), whose
function field is `F` when `F` is finite over `K(j)`
(`AlgebraicCurve.CurveModel.gluedFunctionFieldEquiv`).
