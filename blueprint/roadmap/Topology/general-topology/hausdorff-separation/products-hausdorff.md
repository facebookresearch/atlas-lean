# Products of Hausdorff spaces are Hausdorff

Let $I$ be any index set and $(X_i)_{i\in I}$ a family of Hausdorff topological spaces. Their product
$\prod_{i\in I}X_i$, with the product topology, is Hausdorff. There is no finiteness or countability restriction on $I$.

For discrete factors, the Hausdorff hypothesis is supplied by Mathlib's `DiscreteTopology.toT2Space`. In particular,
this applies to configuration spaces $A^G$ with the prodiscrete topology.

## Sources

- The mathlib Community, `Pi.t2Space`, [Mathlib/Topology/Separation/Hausdorff.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Hausdorff.lean#L393-L395).
- The discrete-factor instance `DiscreteTopology.toT2Space` is in the same source at [lines 343–346](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Hausdorff.lean#L343-L346).
