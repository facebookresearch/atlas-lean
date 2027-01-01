# Closed constraints on a continuous path

Let $T$ and $E$ be topological spaces. Give the space $C(T,E)$ of continuous maps from
$T$ to $E$ the [compact-open topology](../../../../../Topology/function-spaces/compact-open-topology/the-compact-open-topology.md).
For any subset $S\subseteq T$ and any closed set $B\subseteq E$, the set

$$
\{w\in C(T,E): w(t)\in B\text{ for every }t\in S\}
$$

is closed in $C(T,E)$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`ContinuousMap.isClosed_setOfPred_mapsTo`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/CompactOpen.lean#L310-L312) and [topological parameters and topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/CompactOpen.lean#L45-L55).
