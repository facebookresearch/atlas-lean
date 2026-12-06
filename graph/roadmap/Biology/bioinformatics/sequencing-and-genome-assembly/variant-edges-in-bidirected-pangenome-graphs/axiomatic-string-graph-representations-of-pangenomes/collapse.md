# Collapse

Collapse with the equivalence closure of all context-pair identifications.
Consider the span of a path from the first left half to the last right half of `m` consecutive
traversals of the edge with overlapping halves. If the V-blocks between them have lengths
`k-1+t_1, …, k-1+t_{m-1}`, the overlap in the `i`-th block identifies the columns `u_n` and
`u_{n+t_i}` wherever both occur. Deleting the duplicated halves leaves a span of length
`k-1+t_1+…+t_{m-1}`, which is `k-1+(m-1)t` when every shift equals `t`. The quotient applies to all
surviving positions, including every other occurrence of an identified vertex.
