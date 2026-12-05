# Graph Coord

The value of the graph chart of `g` at a `k`-plane `V`: if `V` lies in `chartSource g`, it is
the unique linear map `A : ℝᵏ →L[ℝ] ℝⁿ⁻ᵏ` such that `(g v).2 = A (g v).1` for every `v ∈ V`
(`graphCoord_spec`, `graphCoord_eq_iff`), so that `g` maps `V` onto the graph of `A`; outside
`chartSource g` it is `0`.
