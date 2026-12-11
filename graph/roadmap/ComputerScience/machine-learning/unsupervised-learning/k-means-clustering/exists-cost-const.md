# The cost along every run is eventually constant

Let $x_i$ ($i \in \iota$, a finite type)
be finitely many points in a real inner product space, and let $a_t$ and $c_t$ be the assignments
and centers of a run of Lloyd's algorithm. Then there is a time $T$ from which the $k$-means cost
of $a_t$ and $c_t$ equals the cost at time $T$. Only the cost is claimed to stabilize: with ties
broken arbitrarily, the assignments themselves may keep changing. The next centers are exactly
`centers` of the current assignment, so an empty cluster resets to the zero vector.
