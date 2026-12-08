# Integral reserve Receipt eq of layers

For probability laws `μ i` with `secondHighestBid ≤ K` almost surely and a reserve `r ≥ 0`:
if `P(r ≤ highestBid) = ofReal s` with `s ≥ 0`, and `∫⁻ t in Ioi r, P(t < secondHighestBid) =
ofReal I` with `I ≥ 0`, then the expected receipt of the second-price auction with reserve `r` is
`r s + I`. The sale probability is inclusive and the tail of the second-highest value is
strict, as in the proof of Lemma 7 of Jin, Lu, Tang and Xiao; the lemma as printed has the
strict sale probability `1 - D₁(r)`, which differs when the highest value has an atom at `r`.

## Sources

- Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §4, proof of Lemma 7, credited there to Cesa-Bianchi et al. The proof counts ties at the reserve as sales.
