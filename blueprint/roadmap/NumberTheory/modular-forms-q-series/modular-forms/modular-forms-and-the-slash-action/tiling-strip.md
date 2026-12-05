# Tiling of the strip by the translates of a fundamental domain

Let `Γ` be a subgroup of
`SL(2, ℤ)` containing `Γ∞ = {± Tⁿ}`, for instance `Γ₀(N)`, let `D = ⋃ⱼ γⱼ • 𝒟` be its fundamental
set `gammaFundamentalSet Γ`, over representatives `γⱼ` of `Γ \ SL(2, ℤ)`, and let `r` run over
representatives of `Γ∞ \ Γ`. Then, for the hyperbolic measure,
* the translates `r • D` are pairwise disjoint up to sets of measure zero;
* their union `U` (`ModularGroup.translatesOfFundamentalSet Γ`) is a fundamental domain for the
  translations `z ↦ z + n`, `n ∈ ℤ`;
* for every measurable `G : ℍ → [0, ∞]` with `G (z + 1) = G z`, and likewise for every Banach-valued
  `G` with `G (z + 1) = G z` (Bochner integrals), `∫_U G dμ = ∫_strip G dμ`, the strip being
  `0 ≤ re z < 1`.

## Sources

- H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 21 (notes by B. Mirza): the unfolding of the integral over `SL₂(ℤ) \ ℍ` into the integral over `U \ ℍ = {x + iy : 0 ≤ x ≤ 1, y > 0}`, `U` the upper unipotent matrices (formula (2)), for level one.
