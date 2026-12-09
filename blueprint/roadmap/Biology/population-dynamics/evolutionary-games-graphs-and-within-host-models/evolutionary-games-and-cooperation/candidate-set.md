# Candidate set for memory-one best responses

For stage payoffs `R, S, T, P` and opponents
`q⁽¹⁾, …, q⁽ᴺ⁾` (`qs`), let `F(p) = ∑ᵢ u_{q⁽ⁱ⁾}(p)` be the total long-run payoff
(`longRunPayoff`). The candidate set `S_q` is the set of `p ∈ [0, 1]⁴` for which some set `J`
of coordinates has `p_j ∈ {0, 1}` for every `j ∈ J` and, for every coordinate `k ∉ J`, the
partial derivative of `F` in `p_k` exists at `p` and is `0`: the function
`t ↦ F(p with p_k replaced by t)` has derivative `0` at `t = p_k`. It also contains the vertices
`{0, 1}⁴`.

## Sources

- N. E. Glynatsi and V. A. Knight, Scientific Reports 10 (2020), 17287, Theorem 2, Eq. (11), within `[0, 1]⁴`: the source takes `p ∈ ℝ⁴`, and the restriction to `[0, 1]⁴` is this definition's.
