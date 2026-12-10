# Number of orders with a given predecessor coalition

For a player `i` and a coalition
`S` with `i ∉ S` among `n` players, exactly `|S|! (n - 1 - |S|)!` orders give `i` the
predecessors `S`: the members of `S` fill the first `|S|` positions in any order, `i` comes next,
and the remaining players fill the rest in any order (Jain and Mahdian, “Cost Sharing,”
*Algorithmic Game Theory* (2007), §15.6.1, p. 403). When `i ∈ S` there is no such order
(`card_orders_predecessors_eq_of_mem`).
