# Directed Hamiltonian path in the graph of an incidence matrix

For a matrix `M` with rows
indexed by the vertices `V` and columns by the edges `E`, an ordering `order` of the $k + 1$
vertices and edges `arcs i`, $i < k$: the column of `arcs i` is $1$ at `order (i + 1)`, $-1$ at
`order i` and $0$ elsewhere. Reading each nonzero column of `M` as an arc from its $-1$ entry to
its $+1$ entry, the arcs `arcs 0`, …, `arcs (k - 1)` form a directed path through all the
vertices, in the order `order 0`, …, `order k`.

## Sources

- introduced here, for the directed Hamiltonian paths of T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Results, condition (ii.a), which are stated there for the network with incidence matrix $\bar B$, as directed paths visiting all the oscillators exactly once.
