# Clocked resetting converts reachability to bounded infinite computation

Let $C'$ be the [clocked resetting machine](clocked-reset-machine.md) for a two-counter machine $C$ and a subset $F$ of its locations. A finite computation of $C$ visits a location in $F$, possibly at its initial configuration, if and only if $C'$ has an infinite computation in which the sum of the three counter values at every configuration is at most some fixed nonnegative integer $k$.

## Depends on

- [Clocked resetting machine](clocked-reset-machine.md)

## Proof depends on

None.

## Sources

- Pierre Ganty and Rupak Majumdar, "Algorithmic verification of asynchronous programs", ACM Transactions on Programming Languages and Systems 34(1), Article 6, 2012, doi:10.1145/2160910.2160915; arXiv:1011.0551v3, Section 7.5, first observation in the proof of Theorem 7.11, p. A:37.
