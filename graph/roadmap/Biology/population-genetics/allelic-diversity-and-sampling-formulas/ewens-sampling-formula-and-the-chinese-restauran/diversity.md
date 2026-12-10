# Pitman's `α`-diversity

**Pitman's `α`-diversity** of a path `x` of allelic partitions: the limit of
`K_n / n^α = (x n).parts.card / n^α` as `n → ∞` (Pitman 2006, §3.3; the random variable
`S_{α,θ}` of Bercu and Favaro 2024, (6)). Where the sequence has no limit, `limUnder` returns
an unspecified real number (`Classical.epsilon`), so the value is meaningful only where the limit
exists.
