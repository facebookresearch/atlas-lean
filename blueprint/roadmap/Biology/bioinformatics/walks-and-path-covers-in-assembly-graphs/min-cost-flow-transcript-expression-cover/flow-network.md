# Flow network (Definition 1)

A flow network on a node type `V` consists of a finite set
`E` of ordered pairs (edges, `E ⊆ V × V`), nodes `s` and `t` such that a node has no incoming
edge exactly when it is `s` and has no outgoing edge exactly when it is `t`, and flow values
`f : V × V → ℕ` with `0 < f e` for every `e ∈ E` and conservation of flow
`∑_{(u, v) ∈ E} f (u, v) = ∑_{(v, w) ∈ E} f (v, w)` at every node `v` with `v ≠ s` and
`v ≠ t`. Values of `f` off `E` are not used.

## Sources

- Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.2, Definition 1.
