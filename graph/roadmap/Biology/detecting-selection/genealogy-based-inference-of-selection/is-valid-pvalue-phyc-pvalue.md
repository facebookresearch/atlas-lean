# The PhyC p-value is valid

On a branch type `β` whose singletons are measurable, if the
placements `Y : Fin n → Ω → β` on a measurable space `Ω` satisfy the PhyC null for the branch
lengths `ℓ : β → ℝ` under a measure `μ` on `Ω` (`h : IsBranchLengthNull ℓ μ Y`) and the branch
lengths are all nonnegative (`hℓ : ∀ b, 0 ≤ ℓ b`), then for every resistant branch set
`R : Finset β` the p-value
`ω ↦ phycPValue ℓ R n (hitCount R (fun i => Y i ω))` at the observed count is valid
(`IsValidPValue`): for every `s ∈ [0, 1]`, it is at most `s` with `μ`-measure at most `s`.

## Sources

- derived; Farhat et al. (2013), Online Methods, require a SNP's p-value to be below `0.05` under every phylogeny and ancestral reconstruction method to call it a candidate.
