# Slack All process

For disjoint finite sets `A, B`, `k ∈ B`, curves `rr i, rb i`, shares `d i`, and reals `Rγ,
Rγk, δ, v, ub`: if on `[v, ub]` every `i ∈ A` has `buyerPot (rb i) p = buyerPot (rr i) p - d i`
and `0 ≤ buyerPot (rb i) p`, every `i ∈ B` has `0 ≤ buyerPot (rr i) p`, `Rγk = Rγ + ∑ i ∈ A, d
i`, and `Rγ + ∑ i ∈ A ∪ B, buyerPot (rr i) p ≤ R p - δ`, then for every `p ∈ [v, ub]`, `Rγk +
log (1 + p * (1 - (1 - sellQuantile (rr k) p)) / (1 - sellQuantile (rr k) p)) ≤ R p - δ`.
