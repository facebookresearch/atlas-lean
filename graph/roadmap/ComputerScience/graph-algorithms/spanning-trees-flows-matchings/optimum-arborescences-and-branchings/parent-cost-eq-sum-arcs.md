# Parent-map arc cost

On a finite vertex type with a `Fintype` enumeration and decidable
equality, suppose the arcs of `H` are exactly `(v, p v)` for `v ≠ r`. For an arc-cost function
`c` with values in an additive commutative monoid, the sum of `c v (p v)` over all vertices
except `r` equals the sum over the ordered endpoint pairs that are arcs of `H`. Each pair
contributes once, regardless of repeated neighbors in the adjacency lists. This is the
endpoint-indexed form of the arc sum in Edmonds, *Optimum Branchings*, Section 2, p. 233.
