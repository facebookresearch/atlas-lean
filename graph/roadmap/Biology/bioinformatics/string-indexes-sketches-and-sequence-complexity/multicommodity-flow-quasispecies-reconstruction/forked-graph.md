# Forked read graph

The digraph on `ForkedVertex A m` with the arcs `base x → base y` for
the arcs `x → y` of the read graph with `x` the source or `y` the sink, the arcs
`base x → fork i w _` for the reads `x` of `A i` in `block A m i w`, and the arcs
`fork i w _ → base y` for the reads `y` of `A (i + 1)` in `block A m i w`; there are no other
arcs.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Figure 1 (the forked read graph `H`).
