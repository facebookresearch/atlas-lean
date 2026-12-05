# NO instances of small-set expansion

An instance `(n, E)`, a vertex count `n` with a list
`E` of pairs of natural numbers, is a NO instance when `n ≥ 1`, its graph
`Cslib.Complexity.Karp.edgeGraph n E` is `d`-regular for some `d ≥ 1`, and every nonempty vertex
subset `S` of measure `|S| / n = δ` has edge expansion `Φ(S)` at least `1 - η`. When no
nonempty subset has measure `δ` (for instance when `δ = 0`), the last condition holds
vacuously.

## Sources

- P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture", STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion problems", CCC (2012).
