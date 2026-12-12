# Demands of the forked graph

`d(base x, fork) = c(x)`, `d(fork, base y) = c(y)` for the
vertex weights `c = ReadVertex.weight`, and `d = 0` on all other pairs, in particular on the
source and sink arcs.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the edge weight function `d` of `H`).
