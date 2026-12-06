# NIMFA equations and their steady states

For a finite connected simple undirected graph
with at least two vertices and adjacency matrix `A`, infection rate `β > 0` and recovery rate
`δ > 0`, put `τ = β / δ`. The NIMFA system is `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`
(the network Levins model with colonization matrix `β • A` and extinction rates `δ`): a
function `v` solves it if and only if, for every `t ≥ 0` and every node `i`,
`v̇ᵢ = -δ vᵢ + β (1 - vᵢ) ∑ⱼ aᵢⱼ vⱼ`. Every nonzero equilibrium `E` in the cube `[0, 1]ⁿ`
satisfies `Eᵢ = 1 - 1 / (1 + τ ∑ⱼ aᵢⱼ Eⱼ)` for every `i`.

Solutions are defined for all nonnegative times, with the two-sided derivative of
`LevinsNetwork.IsSolution` at every `t ≥ 0`, including `t = 0`.

## Sources

- B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around the epidemic threshold", Journal of Mathematical Biology (2020), https://doi.org/10.1007/s00285-020-01542-6; P. Van Mieghem, J. Omic and R. Kooij, "Virus spread in networks", IEEE/ACM Transactions on Networking 17 (2009), 1–14; A. Lajmanovich and J. A. Yorke, "A deterministic model for gonorrhea in a nonhomogeneous population", Mathematical Biosciences 28 (1976), 221–236.
