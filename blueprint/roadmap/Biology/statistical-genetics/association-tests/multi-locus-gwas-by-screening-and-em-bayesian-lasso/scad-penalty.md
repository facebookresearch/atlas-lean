# Scad Penalty

The SCAD (smoothly clipped absolute deviation) penalty with parameters `λ` (`lam`) and `γ`
(`gamma`) at `t ≥ 0`: `λ t` if `t ≤ λ`, `(γ λ t − (t² + λ²)/2) / (γ − 1)` if `λ < t ≤ γ λ`, and
`λ² (γ + 1) / 2` if `γ λ < t`.
