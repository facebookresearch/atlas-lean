# From Wait-Only repeated coverability to repeated visits to a tagged location

Let $t$ be the designated broadcast in a Wait-Only protocol with no broadcast self-loops and no reception from the initial state. The reduction of Guillou, Sangnier and Sznajder constructs a vector addition system with states (VASS) and a set of tagged locations. A VASS has a finite set of control locations, a finite set of nonnegative integer counters and a finite set of directed edges. An edge takes the system from its source to its target, possibly the same location, and adds its integer update vector to the counters. It is enabled exactly at its source when the resulting counters are all nonnegative. Runs start at the initial location with all counters zero.

Use the simulation of §3.2 of Guillou, Sangnier and Sznajder. A waiting state has an outgoing reception; all other states are action states. Each summary consists of a set of waiting states, an exit action state and an identifier between $1$ and $w+1$, where $w$ counts the waiting states. A set of summaries is coherent if distinct summaries with the same exit have different identifiers and disjoint sets of waiting states. The construction in §5 makes a tagged copy of each location given by a coherent set, including the empty set. For each edge simulating $t$, it adds an edge with the same source and counter update to the tagged copy of its destination. Each tagged copy has a zero-update edge back to its original location.

The repeated coverability instance is positive if and only if there exist a tagged location and an infinite run of this VASS that visits that location infinitely often.

## Depends on

- [Broadcast protocols and their networks](broadcast-protocols-and-their-networks.md)
- [Repeated coverability of a broadcast transition](repeated-coverability-of-a-broadcast-transition.md)

## Proof depends on

None.

## Expansion

The summary construction still needs its precise counter and transition rules. Its correctness for infinite runs must relate repeated visits to a tagged location to repeated broadcasts by one process in a single finite population, in both directions.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, [*Wait-Only Broadcast Protocols Are Easier to Verify*](https://doi.org/10.4230/LIPIcs.MFCS.2025.53), MFCS 2025, LIPIcs 345, §2, pp. 53:3–53:5 (protocols, action states, RepCover, Remark 2.4 and VASS), §3.2, pp. 53:7–53:9 (summaries and simulation), §5, p. 53:15 (tagged locations and the equivalence between Theorems 5.1 and 5.2).
