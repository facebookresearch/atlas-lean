# State

The **state vector** `a_v ∈ {0, …, k - 1}^C` of the vertex `v` (Supplementary Definition 9,
the rows of `θ(T)`): `T.state v c = T.stateAux N v c`, where `N = |Vertex C k|` is the number
of vertices. That is, `T.state v c` is the state `i` of the first vertex of the form `v(c,i)` among
`v, up(v), …, up^(N-1)(v)`, and `0` if the root comes first or there is none.

## Sources

- arXiv:1604.02605, Supplementary Definition 9, Eq. (4).
