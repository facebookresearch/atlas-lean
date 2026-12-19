# Supremum norm of a continuous map on a compact space

Let $X$ be a compact topological space, let $E$ be a seminormed additive commutative group, and let $f:X\to E$ be continuous. Its seminorm as a continuous map is

$$\|f\|=\sup_{x\in X}\|f(x)\|.$$

The formula also covers the empty domain: the function seminorm and the real supremum on the right are then both taken to be zero.

## Sources

- The mathlib Community, *mathlib4*, [`ContinuousMap.norm_eq_iSup_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Compact.lean#L238-L239), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
