# A continuous map from a compact space to a Hausdorff space is closed

Let $X$ be compact, $Y$ Hausdorff, and $f:X\to Y$ continuous. For every closed $C\subseteq X$, the image $f(C)$ is closed in $Y$. The map need not be injective or surjective.

## Proof

The [closed subset $C$ is compact](../closed-subset-compact.md). Its [image is compact](../../general-topology/compactness/compact-subsets/image-of-compact-subset.md) by continuity on $C$. Only the [last step, from compact to closed](../../general-topology/hausdorff-separation/compact-in-hausdorff-closed.md), uses Hausdorffness of $Y$.

## Sources

- James R. Munkres, *Topology*, 2nd ed. (2000), §26, proof of Theorem 26.6 (closedness of the map). For the theorem statement, see [Gardner, §26, p. 6](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-26.pdf#page=6).
- [`Continuous.isClosedMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Hausdorff.lean#L680 "Continuous.isClosedMap"), closed-map assertion.
