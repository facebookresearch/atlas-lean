# Membership in the overlap words

`w ∈ blockKeys A m i` exactly when `i + 1 < m` and some
reads `r`, `r'` have `Precedes A i r r'` with `w` the suffix of `r` of length
`overlapLength A i`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (consistent overlaps of `A_i` and `A_{i+1}`).
