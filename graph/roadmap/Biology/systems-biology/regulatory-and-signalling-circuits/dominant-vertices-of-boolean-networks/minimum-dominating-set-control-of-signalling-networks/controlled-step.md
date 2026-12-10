# Controlled Step

The controlled one-step map `F` for a set `U` of nodes, local maps `f i : ℝ^n → ℝ`, a state
`a ∈ ℝ^n` and a control `u`: a node `i` of `U` moves to its node control `u_node i`, while a
node `i` outside `U` applies `f i` to `a` with each value `a j` for `j ∈ U` replaced by the
edge control `u_edge j i`. When each local map depends only on the node's in-neighbours in
the network `E`, the replacement only matters along edges leaving `U`.
