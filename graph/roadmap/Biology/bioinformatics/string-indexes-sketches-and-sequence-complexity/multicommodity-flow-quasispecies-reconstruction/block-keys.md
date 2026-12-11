# Overlap words

For `i + 1 < m`, the words `w` that are the suffix of length
`overlapLength A i` of some read `r` of `A i` with `Precedes A i r r'` for some read `r'` of
`A (i + 1)`; empty when `i + 1 ≥ m`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the overlaps along which consecutive reads are consistent).
