# Effective degree of an unweighted regular graph

Let `G` be a connected `k`-regular simple
graph on a finite vertex set, weighted isothermally: `w_ij = 1/k` when `i` and `j` are adjacent and
`w_ij = 0` otherwise. Then every vertex has Simpson degree `κ_i = k`, and the effective degree is
`κ̃ = k`. For `k ≥ 1` this weighting is isothermal, as in the source. For `k = 0` the graph is a
single vertex with `W = 0`, which is not isothermal, and both equalities hold only by Lean's
conventions `0⁻¹ = 0` and `x / 0 = 0`.

## Sources

- B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs", Nat. Commun. 10 (2019) 5107, Results, "Condition for success", the text after Eq. (3), and Fig. 2b.
