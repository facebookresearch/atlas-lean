# Read arcs

`read i r _ → read j r' _` is an arc of the read graph exactly when
`j = i + 1` and the suffix of `r` of length `overlapLength A i` is the prefix of `r'` of that
length (`OverlapMatch`).

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (edges `(u, v)` with `r_u ≺ r_v`).
