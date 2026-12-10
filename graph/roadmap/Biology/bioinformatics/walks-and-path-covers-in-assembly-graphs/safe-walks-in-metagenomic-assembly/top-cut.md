# Topological ordering cuts

For a vertex numbering `ord : V → ℕ` and `i : ℕ`, the top-cut
`topCut tail head ord i` is the finite set of arcs `e` with `ord (tail e) < i ≤ ord (head e)`, the
arcs leaving `{v | ord v < i}`.

With `ord vⱼ = j - 1` along a topological ordering `v₁, …, vₙ` this is the source's cut
`A⁺(Sᵢ)` of arcs leaving `Sᵢ = {v₁, …, vᵢ}`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 2, "Terminology".
