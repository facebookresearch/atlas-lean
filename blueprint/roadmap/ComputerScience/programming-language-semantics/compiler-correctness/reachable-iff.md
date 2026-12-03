# Root and walk characterization of reachable cells

An allocated cell `v` is reachable in
`H` if and only if some root `r` is related to `v` by the reflexive-transitive closure of the
pointer edges of `H`, so a root itself needs no outgoing edge to be reachable.
