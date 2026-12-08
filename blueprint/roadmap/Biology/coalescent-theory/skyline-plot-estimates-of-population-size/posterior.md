# Skygrid multilocus coalescent model

**Skygrid multilocus coalescent model** (Gill et al. 2013). The grid points `x 0, …, x (M - 1)`
(the source's `x₁ < ⋯ < x_M`, the last being the cutoff) and the log population sizes
`γ : Fin (M + 1) → ℝ` give the effective population size `N_e(t) = exp (γ (cell x t))`
(`popSize`), where the cell `cell x t` of the time `t` is the number of grid points below `t`.
Each of the `J` loci has a genealogy `g j`, the list of its intervals between consecutive sampling
and coalescent times (`LineageInterval`). An interval with `n` lineages is split into its parts in
the cells: the part in the cell `k` has length `Δ` (`cellLength`) and the factor
`(C(n, 2) / exp (γ k)) ^ δ * exp (-C(n, 2) Δ / exp (γ k))` (`pieceFactor`), where `δ = 1` if the
interval ends in a coalescence and its end lies in the cell `k`, and `δ = 0` otherwise. The
likelihood `likelihood x g γ` is the product of these factors over the parts, the intervals and
the loci, and `posterior a b x g γ τ` is its product with the first-order random-walk prior
density `τ ^ (M / 2) * exp (-(τ / 2) * ∑_{k < M} (γ (k + 1) - γ k) ^ 2)` of `γ` with precision `τ`
(`ProbabilityTheory.randomWalkPriorDensity`) and with `ProbabilityTheory.gammaPDFReal a b τ`,
which for `a, b > 0` is the gamma density of `τ` with shape `a` and rate `b`. For such `a` and `b`,
Gill et al. (2013, equation (16)) take the posterior density of `(γ, τ)` given the genealogies to
be proportional to it.
