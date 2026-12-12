# Exists monomorphic invasion fronts

Formally, the pressure-driven phenotype model has a positive minimal speed
threshold, and every speed above it admits a monomorphic travelling front.
On occupied positions the phenotype strictly increases from `0` towards `Y`
and the density strictly decreases from its supremum `ρ_M` (approached at `-∞`) towards zero.
Pressure and density are slaved to phenotype. The mobility/proliferation
trade-off sorts proliferative cells into the bulk and more mobile, weakly
proliferative cells towards the leading edge.

The statement concerns the leading-order WKB system obtained by setting
`ε = 0` in `wkbResidual`; it does not assert rigorous convergence of exact
finite-mutation PDE solutions. Its approximating densities have finite mass,
zero phenotype boundary flux, pointwise logarithmic-phase convergence on
occupied positions and convergence against continuous phenotype test functions
to the weighted Dirac profile. The minimal speed is the least nonnegative
threshold above which all speeds give fronts; no front at the threshold is required.

Pressure attainability and a continuous strictly increasing inverse on the
entire pressure interval are explicit. Proliferation is continuous on the
closed phenotype interval and strictly decreasing there, with endpoint values
`r 0 = 1` and `r Y = 0`; these make the source's monotonicity and endpoint
regularity explicit. Interior differentiability interprets `∂_y R` classically.
Real parameters encode finite values. Explicitly, `Y, P_M, ρ_M > 0`; the mobility `μ` is
nondecreasing on `[0, Y]` with `0 < μ(0) < μ(Y)`; and the pressure law `Π` is continuous on
`[0, ∞)` with `Π(0) = 0` and is differentiable with `Π′ > 0` on `(0, ∞)`, with `Π(ρ_M) = P_M`.

## Sources

- T. Lorenzi, K. J. Painter and C. Villa, "Phenotype structuring in collective cell migration: a tutorial of mathematical models and methods", Journal of Mathematical Biology (2025), "Concentration phenomena across travelling waves", Equations (17), (49), (57), (58), (61)–(63), (65), (66), (68), https://doi.org/10.1007/s00285-025-02223-y.
