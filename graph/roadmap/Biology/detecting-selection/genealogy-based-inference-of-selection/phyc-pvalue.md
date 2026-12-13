# Phyc PValue

The **PhyC p-value** of `x` events on the resistant branch set `R : Finset β` among `n`
events, for the branch lengths `ℓ : β → ℝ`: the binomial upper tail
`binomTail n x p = ∑_{x ≤ k ≤ n} C(n, k) p ^ k (1 - p) ^ (n - k)` at the resistant fraction
`p = resistantFraction ℓ R`, an empty sum when `x > n`.

## Sources

- the roadmap page's one-sided p-value `P(X ≥ x)` in closed form (derived: Farhat et al. (2013), Online Methods, estimate it from 10,000 redistributions).
