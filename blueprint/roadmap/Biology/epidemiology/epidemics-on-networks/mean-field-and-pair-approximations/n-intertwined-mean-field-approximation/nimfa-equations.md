# NIMFA equations and their steady states

**NIMFA equations and their steady states.** For a finite simple undirected graph with
adjacency matrix `A`, infection rate `β > 0` and recovery rate
`δ > 0`, put `τ = β / δ`. The NIMFA system is `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`
(the network Levins model with colonization matrix `β • A` and extinction rates `δ`): a
function `v` solves it if and only if, for every `t ≥ 0` and every node `i`,
`v̇ᵢ = -δ vᵢ + β (1 - vᵢ) ∑ⱼ aᵢⱼ vⱼ`. Every equilibrium `E` satisfies
`Eᵢ = 1 - 1 / (1 + τ ∑ⱼ aᵢⱼ Eⱼ)` for every `i`.

Solutions are defined for all nonnegative times, with the two-sided derivative of
`LevinsNetwork.IsSolution` at every `t ≥ 0`, including `t = 0`.

## Sources

- B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around the epidemic threshold", Journal of Mathematical Biology 81 (2020), 1299–1355, https://doi.org/10.1007/s00285-020-01542-6, Section 1 (Definition 1 and equation (1), the homogeneous NIMFA (4), and the steady state of Definition 2, equation (3)).
