# Control

A control on `n` nodes: a pair `(u_node, u_edge)` of a real number `u_node i` for each node
`i` and a real number `u_edge j i` for each ordered pair of nodes `(j, i)`. The controlled
step for a set `U` reads `u_node i` only for nodes `i` of `U` and `u_edge j i` only for
`j ∈ U` and `i ∉ U`; when each local map depends only on in-neighbours, only the entries
`u_edge j i` for edges `j → i` leaving `U` matter. Ravindran et al. (2019, Methods) take the
control to be the vector of the entries `u_node i` for the nodes of `U` and `u_edge j i` for
the edges `j → i` outgoing from `U` (Condition (#1)).
