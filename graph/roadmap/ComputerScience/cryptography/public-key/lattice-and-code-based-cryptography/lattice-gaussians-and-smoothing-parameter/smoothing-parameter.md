# Smoothing parameter of a lattice

For a full-rank lattice `L` in a
finite-dimensional real inner-product space and `ε : ℝ`, the smoothing parameter `η_ε(L)`
is the infimum of the widths `s > 0` with
`gaussianMass (1 / s) 0 (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε`, where
`dualLattice L` is the dual lattice. Here the mass is `gaussianMass (1 / s) 0` evaluated
on the nonzero points of the dual. The right side is `ENNReal.ofReal ε`, which is `0` for
`ε ≤ 0`; for `ε > 0` this is the usual `ρ_{1/s}(L^* ∖ {0}) ≤ ε`. Discreteness and full
rank are expressed by `DiscreteTopology L` and `IsZLattice ℝ L`.

## Sources

- D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian Measures", SIAM Journal on Computing 37(1), 2007.
