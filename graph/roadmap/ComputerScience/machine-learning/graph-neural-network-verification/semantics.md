# Semantics

The semantics of aggregate-combine `n`-GNNs whose activations are named by `α` and
evaluated by `σ : α → ℚ → ℚ`, as data with its defining equations: an `n`-graph is undirected
iff its edges are symmetric; `ξ^{(0)}(v)` is the 0/1 color indicator vector of `v`;
`ξ^{(ℓ)}(v) = σ_ℓ(C_ℓ ξ^{(ℓ-1)}(v) + A_{ℓ,out} ∑_{(v,u) ∈ E} ξ^{(ℓ-1)}(u) +
A_{ℓ,in} ∑_{(u,v) ∈ E} ξ^{(ℓ-1)}(u) + R_ℓ ∑_{u ∈ V} ξ^{(ℓ-1)}(u) + b_ℓ)`, where `σ_ℓ` is `σ` of
the activation name of layer `ℓ`, applied entrywise; `N` accepts `(G, v)` iff the first entry of
`ξ^{(L)}(v)` is at least `1/2`; `N` is local iff all `R_ℓ = 0`, outgoing-only iff all
`A_{ℓ,in} = 0`, satisfiable iff it accepts some `(G, v)`, and universally satisfiable iff for
some `G` it accepts every `(G, v)`. Graphs range over `n`-graphs on finite vertex types
`V : Type`; (universal) satisfiability ranges over nonempty finite ones.
An empty sum (no out- or in-neighbors) is the zero vector.
