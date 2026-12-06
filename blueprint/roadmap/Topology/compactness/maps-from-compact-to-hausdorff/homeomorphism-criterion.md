# Homeomorphisms from a compact space to a Hausdorff space

Let $X$ be a compact topological space, $Y$ a Hausdorff topological space, and $f:X\to Y$ a function. Then $f$ is a [homeomorphism](../../topological-spaces/homeomorphism.md) if and only if it is continuous and bijective. In particular, it is the inverse of this very bijection that is continuous; the conclusion does not merely assert that some homeomorphism between the two spaces exists.

## Proof

One direction is the definition of homeomorphism. Conversely, $f$ is a [closed map](closed-map.md). For every closed $C\subseteq X$, the preimage of $C$ under the inverse function is $f(C)$, which is closed in $Y$. Thus the inverse is continuous.

## Sources

- James R. Munkres, *Topology*, 2nd ed. (2000), §26, Theorem 26.6 (the nontrivial implication). See also [Gardner, §26, p. 6](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-26.pdf#page=6).
- [`isHomeomorph_iff_continuous_bijective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homeomorph/Lemmas.lean#L542 "isHomeomorph_iff_continuous_bijective"), the equivalence for the given function.
