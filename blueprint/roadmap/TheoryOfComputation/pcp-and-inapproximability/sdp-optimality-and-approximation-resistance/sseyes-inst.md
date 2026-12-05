# YES instances of small-set expansion

An instance `(n, E)`, a vertex count `n` with a list
`E` of pairs of natural numbers, is a YES instance when `n ≥ 1`, its graph
`Cslib.Complexity.Karp.edgeGraph n E` is `d`-regular for some `d ≥ 1`, and some nonempty vertex
subset `S` of measure `|S| / n = δ` has edge expansion `Φ(S)` at most `η`, where `Φ` is
`MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann.Φ`.

## Sources

- P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture", STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion problems", CCC (2012).
