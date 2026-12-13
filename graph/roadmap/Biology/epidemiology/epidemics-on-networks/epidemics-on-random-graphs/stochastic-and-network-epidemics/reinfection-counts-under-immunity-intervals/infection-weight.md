# Weight of `r` infections in the discrete hardcore Poisson model

For a real number `β`,
`infectionWeight N L β r` is the weight `StatMech.prob β` of the set of exposure patterns
`ω : Fin N → Bool` with `infections L ω = r`: the sum, over these patterns, of the product
`∏ i, (if ω i then β else 1 - β)`.

## Sources

- the quantity `π_r` of I. Cherednik, *Discrete Poisson hardcore 1D model and applications*, Contemporary Mathematics 823 (2025), 169–187; arXiv:2202.09176 (v3), Section 2, "Adding immunity", where `β` is the probability of an exposure on each day. Its definition as a weight for every real `β` is original to this formalization.
