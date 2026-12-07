# Probability of a pair of strings

`σ^{-(n+k-1)} ∏_t P(S′_t | S_{p+t})`: `S` has i.i.d.
uniform letters and each letter `S′_t` is an independent point substitution (`mutationProb`) of
`S_{p+t}`. The letter `0` stands in for positions past the end of `S`, which do not occur when
`p + m ≤ n`.

## Sources

- J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7) (2023), Results, "Mutation model".
