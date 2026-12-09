# The extremal number of a singleton family

For every finite simple graph $F$ and every $n\in\mathbb N$,

$$
\operatorname{ex}(n,\{F\})=\operatorname{ex}(n,F).
$$

Here the left side is the extremal number for a family and the right side is the usual single-graph extremal number. No edge or nonemptiness assumption on $F$ is needed.

## Proof sketch

For a host on $[n]$, avoiding every member of $\{F\}$ means exactly avoiding $F$. The two defining suprema therefore use the same finite set of hosts and the same edge-count function. This also covers the case where that set is empty.

## Depends on

- [The family extremal number on labelled hosts](labelled-family-extremal-number.md)
- [Extremal number for one forbidden graph](../extremal-number-for-one-forbidden-graph.md)

## Sources

- [Ten Proofs, the host filter and edge-count supremum in `FamilyFree` and `familyExtremal`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/J_CompactnessConjecture.lean#L14-L22)
- [Mathlib, the same supremum for `SimpleGraph.extremalNumber`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Extremal/Basic.lean#L73-L79)
- [Mathlib, equality of finite suprema with equal indexing sets and weights (`Finset.sup_congr`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L85-L89)
