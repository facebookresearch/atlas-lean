# The PhyC p-value is the null probability of at least `x` resistant events

On a branch
type `β` whose singletons are measurable, if the placements `Y : Fin n → Ω → β` on a measurable
space `Ω` satisfy the PhyC null for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω`
(`h : IsBranchLengthNull ℓ μ Y`), then for every resistant branch set `R : Finset β` and every
`x : ℕ`,
`μ.real {ω | x ≤ hitCount R (fun i => Y i ω)} = phycPValue ℓ R n x`.

## Sources

- the roadmap page's one-sided p-value `P(X ≥ x)`, derived from Farhat et al. (2013), description of the PhyC test.
