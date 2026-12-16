# Stationary solution for one population

**Stationary solution for one population** (Sawyer and Hartl 1992). Let `P = 1`, with
relative effective size `ν` and scaled selection coefficient `γ` constant in time, `ν 0 ≠ 0`,
and any scaled migration rates `M` (the migration term vanishes for one population,
`forwardOperator_fin_one`). Let `I` be
a nonempty set of times, `c` a real number and `φ` a density on frequency vectors
`x : Fin 1 → ℝ`, written `φ(s)` at the vector with entry `s`. Then `φ`, taken constant in time,
solves the diffusion equation at the times of `I` (`SolvesDiffusionEquation`), with weighted
density `s (1 - s) φ(s)` tending to `c` as `s → 0⁺` and to `0` as `s → 1⁻`, if and only if `φ`
is the Sawyer–Hartl Poisson-random-field density `prfDensity c (ν 0 * γ 0)` on `(0, 1)`: the
one-population density with `θ = c` and scaled selection coefficient
`σ = ν γ = (N_1 / N_ref) (2 N_ref s_1) = 2 N_1 s_1`, that of the population in units of its own
size.
