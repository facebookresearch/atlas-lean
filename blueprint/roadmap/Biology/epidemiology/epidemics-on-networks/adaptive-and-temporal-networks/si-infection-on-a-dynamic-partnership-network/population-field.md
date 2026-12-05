# Population balance of the binding-site partnership network

For a capacity `n`, reals
`ρ`, `σ`, `μ` and a vector `x : Fin (n + 1) → ℝ`, read as the fractions `x k` of the individuals
with `k` partners, `populationField n ρ σ μ x` is the vector
`μ • (Pi.single 0 1 - x) + x ᵥ* partnerRate n ρ σ μ F`, where `F = (∑ k, (n - k) x k) / n`
(`freeSiteFraction`, with `x / 0 = 0`) is the fraction of free binding sites. The balance
equations `x' = populationField n ρ σ μ x` describe a large population in which individuals are
born with no partner at per-capita rate `μ`, die at per-capita rate `μ`, and change their number
of partners at the rates `partnerRate n ρ σ μ F`.

## Sources

- K. Y. Leung, M. Kretzschmar and O. Diekmann, *SI infection on a dynamic partnership network: characterization of R₀*, J. Math. Biol. 71(1) (2015) 1–56. Section 2: newborns with no partner, death at per-capita rate `μ`, the transition rates, and Eq. (3) for the free-site fraction. Section 3.3: Eq. (18), balance equations of this form for the network with an SI infection superimposed, with the free-site fraction held at `F̄`, and Eq. (20) for the fraction of its individuals with `k` partners. Writing the disease-free network on its own as such a system, with the free-site fraction of `x` in place of `F̄`, is original to this formalization.
