# Tree sequence tables

Tables on a genome `[0, L)`, for a type `S` of allelic states
(Kelleher, Thornton, Ashander and Ralph 2018, section "Tables for succinct tree sequences"): a node
table, a finite list of birth times, where row `u` holds the birth time `τ(u)` of node `u`,
measured backwards (time ago); an edge table, a finite list of edges `(ℓ, r, p, c)` with
`0 ≤ ℓ < r ≤ L`, meaning that on the half-open interval `[ℓ, r)` the node `c` inherits from the
parent node `p`, where `p` and `c` are rows of the node table; a site table, a finite list of
sites, each with a position in `[0, L)` and an ancestral state; and a mutation table, a finite list
of mutations, each naming a row of the site table, a row of the node table (the first node to carry
the mutation) and a derived state.
