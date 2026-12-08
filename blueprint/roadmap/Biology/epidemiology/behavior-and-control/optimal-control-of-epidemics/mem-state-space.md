# The state space is invariant under admissible controls

Let `0 < Rmax`, `Rmin ≤ Rmax` and
`ℛ ∈ Ω_ℛ = controlSet Rmin Rmax τs τf`. A solution of `Ṡ = -ℛ(τ) S I`, `İ = ℛ(τ) S I - I`
(`IsSolution 1 1 ℛ S I`) that starts in `stateSpace` stays in `stateSpace` for all `τ ≥ 0`.

## Sources

- J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González, *Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*, arXiv:2111.05652v1 (2021), Section 2 (the constraint `(S, I) ∈ 𝒳` for all `τ ≥ 0`).
