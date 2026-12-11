# The logarithmic price constraint

Let `v i ≥ 0` and `0 ≤ q i ≤ 1` for every bidder `i`,
and let `p > 1` with `triPriceRev v q p ≤ 1`. Then
`∑ᵢ log (1 + (if p ≤ v i then v i * q i / p else 0)) ≤ log (p / (p - 1))`: only the bidders with
`v i ≥ p` contribute.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, §3 and inequality (17) of Appendix A: the constraint (P3.1) rearranged and relaxed by dropping the factors `1 - q̄ᵢ` (the second relaxation before program (P4)). The source states (17) for all `p > 0`; its right side `ln (p/(p - 1))` is a real logarithm of a positive argument, among positive prices, only for `p > 1`. A bidder with `q i = 1`, where the source's factor has denominator `0`, is covered by the total formula of `triSale`.
