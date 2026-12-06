# Control

A control on `n` nodes: a pair `(u_node, u_edge)` of a real number `u_node i` for each node
`i` and a real number `u_edge j i` for each ordered pair of nodes `(j, i)`. The controlled
step reads `u_node i` only for nodes `i` of the dominating set and `u_edge j i` only for edges
`j → i` leaving it; the other entries are ignored. Ravindran et al. (2019, Methods) take the
control to be the vector of exactly those entries (Condition (#1)).
