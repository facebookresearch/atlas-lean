# Threshold Edges

Thresholding map `γ(W, k)`: the unweighted graph, as an edge set, whose edges
are the `t` node pairs of largest weight with ties broken by the fixed pair
ordering — equivalently, the pairs whose percentile rank is at most `t`, where
`t = k * N_I` counts the edges kept at cost level `k`.
