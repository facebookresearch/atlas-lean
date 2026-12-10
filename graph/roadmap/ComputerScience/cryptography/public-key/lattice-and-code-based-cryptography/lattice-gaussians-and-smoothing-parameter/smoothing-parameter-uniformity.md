# Gaussian smoothing above the smoothing parameter

Let `L` be a full-rank lattice that
is the integer span of the basis `b`, let `ε > 0`, and let `s > 0` with
`s ≥ η_ε(L) = smoothingParameter L ε`. Then the Gaussian of width `s` centred at zero, reduced
modulo `L`, is within statistical distance `ε / 2` of uniform: `statisticalDistance L b s ≤ ε / 2`,
where `statisticalDistance` is `(1/2)∫` over `ZSpan.fundamentalDomain b` of the absolute
difference between `foldedDensity L s` and `uniformDensity L`.

## Sources

- D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian Measures", SIAM Journal on Computing 37(1), 2007, Lemma 4.1.
