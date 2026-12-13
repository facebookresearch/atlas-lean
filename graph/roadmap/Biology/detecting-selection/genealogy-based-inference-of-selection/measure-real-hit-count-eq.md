# Mass function of the resistant hit count

On a branch type `β` whose singletons are
measurable, if the placements `Y : Fin n → Ω → β` on a measurable space `Ω` satisfy the PhyC null
for the branch lengths `ℓ : β → ℝ` under a measure `μ` on `Ω` (`h : IsBranchLengthNull ℓ μ Y`),
then for every resistant branch set `R : Finset β` and every `k : ℕ`, exactly `k` of the `n`
events land on resistant branches with probability
`μ.real {ω | hitCount R (fun i => Y i ω) = k} = C(n, k) p ^ k (1 - p) ^ (n - k)`, where
`p = resistantFraction ℓ R`, `C(n, k) = 0` for `k > n` and `n - k` is truncated at `0`.

## Sources

- the roadmap page's binomial law, derived from Farhat et al. (2013), description of the PhyC test.
