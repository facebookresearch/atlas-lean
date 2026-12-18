# Consistent reads

`Precedes A i r r'`, the source's `r ≺ r'`: `r` is a read of `A i`,
`r'` is a read of `A (i + 1)`, and the suffix of `r` of length `overlapLength A i` equals the
prefix of `r'` of that length, both reads being at least that long (`OverlapMatch`).

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (reads consistent over their overlap).
