# Evaluation of a continuous map at a fixed point is measurable

Let $T$ and $E$ be topological spaces. Give $E$ its Borel $\sigma$-algebra and the space
$C(T,E)$ of continuous maps from $T$ to $E$ the Borel $\sigma$-algebra of the compact-open
topology. For each $t \in T$, the evaluation map

$$
C(T,E) \longrightarrow E, \qquad w \longmapsto w(t)
$$

is measurable.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`ContinuousMap.measurable_eval` and the measurable structure on continuous maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean#L49-L58),
  [`ContinuousMap.compactOpen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/CompactOpen.lean#L49-L55).
