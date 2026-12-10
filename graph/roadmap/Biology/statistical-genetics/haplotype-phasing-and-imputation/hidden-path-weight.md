# Hidden Path Weight

The weight of a hidden state path `p = (p_0, …, p_{M-1})` under the HMM `K`: the initial weight
of `p_0` times the transition weights from `p_{i-1}` to `p_i` for `1 ≤ i < M`. Emission weights are
not included, no transition is taken after the last marker, and the empty path (`M = 0`) has weight
`1`.
