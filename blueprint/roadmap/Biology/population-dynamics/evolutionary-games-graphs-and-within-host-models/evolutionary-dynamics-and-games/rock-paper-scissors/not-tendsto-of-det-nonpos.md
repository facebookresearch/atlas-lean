# No convergence to the rock–paper–scissors rest point when `det A ≤ 0`

For losses
`aᵢ > 0` and wins `bᵢ > 0` with `det A ≤ 0` (`A = rpsMatrix a b`), let `z` be the interior rest
point of the replicator equation of `A`. Then no solution `x` of that equation on `[0, ∞)` with
`x(0)` in the interior of `S₃` and `x(0) ≠ z` converges to `z`.

## Sources

- derived here, by the function `lyapunovFunction a b`; it follows from Theorem 2 of Hofbauer and Sigmund (2003), after Zeeman (1980), by which for `det A = 0` the interior orbits are closed orbits around `z` and for `det A < 0` they converge to the boundary of `S₃`.
