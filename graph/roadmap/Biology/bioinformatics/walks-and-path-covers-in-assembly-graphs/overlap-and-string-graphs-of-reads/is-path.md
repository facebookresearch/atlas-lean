# Path in a graph of reads

`IsPath A x y p` says that `p` is a nonempty list of arcs
`(r, t, ℓ)`, each with `A r t ℓ`, the first leaving `x`, the last entering `y`, and each entering
the read that the next one leaves. Reads may repeat along a path.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (paths `r_{i_1}, …, r_{i_k}` of the overlap graph).
