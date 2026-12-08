# Solution of the backward equations

A curve `F`, with `F t k` standing for `F_k(X; t)`,
solves the backward equations from `x = (x_{00}, x_{01}, x_{10}, x_{11})` on `[0, ∞)` if
`F 0 = x`, `F` is continuous on `[0, ∞)` and at every `t ≥ 0` it has right derivative
`backwardField P (F t)` (`HasDerivWithinAt` on `[t, ∞)`).

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods, Eq. (4) and the initial condition `F_{ij}(X; 0) = x_{ij}`.
