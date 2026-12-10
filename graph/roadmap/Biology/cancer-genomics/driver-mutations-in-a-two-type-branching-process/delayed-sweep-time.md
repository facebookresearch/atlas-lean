# Delayed-sweep comparison times

For a delay `D`, `delayedSweepTime M D 0 = 0`,
`delayedSweepTime M D 1 = nextPointFrom (M 0) 0` and
`delayedSweepTime M D (k + 2) = nextPointAfter (M (k + 1)) (delayedSweepTime M D (k + 1) + D)`,
with `D` read in `[0, ∞]` as `ENNReal.ofReal D`.

## Sources

- J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*, arXiv:2001.01175 (2020), proof of Proposition 14 (the modification in which further mutations are suppressed until every site has the new type).
