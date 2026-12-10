# Instant-sweep comparison times

`instantSweepTime M 0 = 0` and
`instantSweepTime M (k + 1) = nextPointFrom (M k) (instantSweepTime M k)`.

## Sources

- J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*, arXiv:2001.01175 (2020), proof of Proposition 14 (the modification in which every site takes a new type as soon as its first mutation occurs).
