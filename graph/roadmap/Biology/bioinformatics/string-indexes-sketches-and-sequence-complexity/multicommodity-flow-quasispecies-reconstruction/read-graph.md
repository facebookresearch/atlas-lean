# Read graph

The digraph on `ReadVertex A m` whose arcs are `source → read i r _` for
`i = 0`, `read i r _ → sink` for `i + 1 = m`, and `read i r _ → read j r' _` for `j = i + 1` and
`Precedes A i r r'`; there are no other arcs.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the `(m + 2)`-staged read graph `G`).
