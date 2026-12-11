# The excess along the grid steps

Assume `GridConstants a b δ`, `a ≤ u - n δ`, `u ≤ b`,
`gridTheta a b δ * (Φ(u) - Φ(b)) ≤ acc` and `e^{-Rgap b / b} e^{-(1 + δ/a)(Q u - Q b)} ≤ P`. Then
`gridTheta a b δ * (Φ(u - n δ) - Φ(b)) ≤ acc + P * excess (gridTri (Rgap u) (downGrid u δ n))`.
