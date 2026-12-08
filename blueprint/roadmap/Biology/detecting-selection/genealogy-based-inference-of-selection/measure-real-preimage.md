# One event lands in a branch set with probability proportional to its length

On a branch
type `β` whose singletons are measurable, if the placements `Y : Fin n → Ω → β` on a measurable
space `Ω` satisfy the PhyC null for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω`
(`h : IsBranchLengthNull ℓ μ Y`), then for every event `i : Fin n` and every branch set
`S : Finset β`,
`μ.real (Y i ⁻¹' S) = branchSetLength ℓ S / totalLength ℓ`.

## Sources

- derived from Farhat et al. (2013), description of the PhyC test.
