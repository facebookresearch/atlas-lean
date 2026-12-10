# Carrying capacities of a density game

For a payoff matrix `A = (a_ij)` and an abundance
vector `x : ι → ℝ`, the carrying capacity of strategy `i` is `K_i(x) = ∑_j a_ij y_j`, where
`y_j = x_j / ∑_k x_k` (so `K = A *ᵥ y` for `y = populationShare x`, with
`MathlibExt.Biology.Demography.LifeTable.populationShare`), with Lean's convention `x / 0 = 0` in
`y_j`. For nonnegative nonzero `x`, the `y_j` are the strategy frequencies and `K_i(x)` is the
payoff of strategy `i` against the population.

## Sources

- S. Novak, K. Chatterjee and M. A. Nowak, *Density games*, J. Theor. Biol. 334 (2013), 26–34, Eq. (2b).
