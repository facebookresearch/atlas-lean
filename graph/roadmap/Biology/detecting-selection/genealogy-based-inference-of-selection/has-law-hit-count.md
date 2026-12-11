# The resistant hit count is binomial

On a branch type `β` whose singletons are measurable,
if the placements `Y : Fin n → Ω → β` on a measurable space `Ω` satisfy the PhyC null for the
branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω` (`h : IsBranchLengthNull ℓ μ Y`) and the
branch lengths are all nonnegative (`hℓ : ∀ b, 0 ≤ ℓ b`), then for every resistant branch set
`R : Finset β` the number
`ω ↦ hitCount R (fun i => Y i ω)` of events on resistant branches has the binomial law
`binomial n p` with `p = resistantFraction ℓ R = L_R / L`.

## Sources

- the roadmap page's law `X ∼ Binomial(n, L_R / L)`, derived from Farhat et al. (2013), description of the PhyC test.
