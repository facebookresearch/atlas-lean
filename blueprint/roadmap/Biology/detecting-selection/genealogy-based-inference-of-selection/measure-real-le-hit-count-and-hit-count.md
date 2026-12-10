# The source's event has the same probability

On a branch type `β` whose singletons are
measurable, if the placements `Y : Fin n → Ω → β` on a measurable space `Ω` satisfy the PhyC null
for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω` (`h : IsBranchLengthNull ℓ μ Y`)
and the number of events is `n = x + y` for `x y : ℕ` (`hn`), then for every resistant branch set
`R : Finset β` the probability that at least `x` events land on resistant branches and at most `y`
on sensitive branches (those of `Rᶜ`) is
`μ.real {ω | x ≤ hitCount R (fun i => Y i ω) ∧ hitCount Rᶜ (fun i => Y i ω) ≤ y} =
phycPValue ℓ R n x`.

## Sources

- Farhat et al. (2013), Online Methods (the proportion of redistributions with at least `x` resistant and at most `y` sensitive branches).
