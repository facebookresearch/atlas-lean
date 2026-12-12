# State of the Fokker–Planck control problem

For rates `P`, squared noise intensities
`σsq x w = (σ_S², σ_I²)`, a set `Ω ⊆ ℝ²`, a final time `T`, a control `U` and an initial density
`f₀`, `f` is a state for `U` if it is a weak solution of the no-flux Fokker–Planck problem
(`IsDiagonalNoFluxWeakSolution`) with the drift field `V(t, x) = F(x, U(t))` (`drift`) and the
diffusion coefficients `aⱼ(t, x) = σⱼ²(x, U(t))`.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 2, the Fokker–Planck equation (6) with the flux (7) and the zero-flux boundary condition.
