# Squaring on the disc can lose properness when the target is enlarged

Write $D=\{z\in\mathbb C:|z|<1\}$. The holomorphic map $z\mapsto z^2$ from $D$ to $D$ is proper but not invertible. With the same source and formula, the map from $D$ to $\mathbb C$ is not proper. Here properness means that each compact subset of the specified target has compact inverse image in the source.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): both maps have the open disc as their source; only the first has it as target.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): squaring is complex differentiable throughout the open disc.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness of the preimage is taken in the source disc.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): the first map is not injective: $1/2$ and $-1/2$ have the same image.

## Proof depends on

- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): if $K$ is compact in $D$, its image under inclusion is compact in the plane.
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): such a $K$ is closed in the plane. Its preimage by the continuous polynomial on the whole plane is closed there. That preimage lies entirely in $D$, since $|z|^2=|z^2|<1$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the full preimage is therefore closed and bounded in the plane, hence compact, also as a subset of $D$ with its subspace topology. By contrast, the closed unit disc is compact in the plane and its preimage under the second map is all of $D$, which is not compact.

## Related topics

- [No proper holomorphic map from the unit disc to the complex plane](../not-exists-differentiable-on-ball-is-com.md): this gives the nonproperness assertion for every holomorphic map with the enlarged target. It does not address properness of squaring as a disc self-map.
- [An injective holomorphic map is biholomorphic onto its image](is-biholomorphic-on-image-of-inj-on.md): injectivity gives a holomorphic inverse on the image; properness of a holomorphic self-map of the disc does not give injectivity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=33), v4.5 (December 9, 2026), §1.4, Definition 1.4.3 and the example in the prose immediately before Theorem 1.4.4, printed p. 33. The compact-set checks are independent verifications.
- Pinned Mathlib: [properness of positive-degree polynomial evaluation on the whole space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Polynomial.lean#L139-L142), and [the compact-preimage test](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Proper/CompactlyGenerated.lean#L25-L33).
