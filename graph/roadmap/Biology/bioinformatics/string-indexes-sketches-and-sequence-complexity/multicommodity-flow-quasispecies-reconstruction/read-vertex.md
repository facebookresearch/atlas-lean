# Read-graph vertices

`ReadVertex A m` has a source, a sink and a vertex `read i r hr` for
each stage `i < m` and each distinct read `r` of `A i`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (`V(G) = V_1 ∪ … ∪ V_m ∪ {s, t}`, a vertex for each distinct read).
