# Continuous precomposition on path spaces

Let $S,T,E$ be topological spaces and let $h:S\to T$ be continuous. Give the spaces of
continuous maps $C(T,E)$ and $C(S,E)$ their
[compact-open topologies](../../../../../Topology/function-spaces/compact-open-topology/the-compact-open-topology.md).
The map

$$
C(T,E)\longrightarrow C(S,E),\qquad w\longmapsto w\circ h
$$

is continuous.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`ContinuousMap.continuous_precomp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/CompactOpen.lean#L166-L170)
  and [topological parameters and topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/CompactOpen.lean#L49-L55).
