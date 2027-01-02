# Testing measurability into a continuous function space by evaluation

Let $T$ and $E$ be second-countable topological spaces. Suppose each neighborhood of a
point of $T$ contains a compact neighborhood of that point, and each point of $E$ and
closed set not containing it have disjoint neighborhoods. Equip $E$ with its Borel
$\sigma$-algebra and the space $C(T,E)$ of continuous maps with the Borel $\sigma$-algebra
of the compact-open topology.

For a measurable space $S$, a map $F : S \to C(T,E)$ is measurable if and only if, for
every $t \in T$, the map $s \mapsto F(s)(t)$ from $S$ to $E$ is measurable.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`ContinuousMap.measurable_iff_eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean#L147-L158),
  [measurable structure and hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean#L49-L69),
  [`LocallyCompactSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Filter.lean#L327-L330) and
  [`RegularSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Regular.lean#L78-L81).
