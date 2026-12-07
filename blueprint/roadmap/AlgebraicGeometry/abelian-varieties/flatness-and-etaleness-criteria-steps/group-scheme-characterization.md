# Group schemes over a base

A scheme `G` over an arbitrary scheme `S`, with multiplication
`m : G ×ₛ G → G` over `S`, is a group scheme precisely when the induced multiplication makes
`G(T)` a group for every scheme `T` over `S`. Equivalently, `G` has a group-object structure in
`Over S` with multiplication `m`; bundled group schemes are `Grp (Over S)`.
A morphism over `S` is a group-scheme homomorphism precisely when it preserves multiplication:
identity preservation in `IsMonHom` follows from this condition for group objects.
The refinements `isSmooth`, `isFlat`, and `isSeparated` refer to the structure morphism;
`isFiniteTypeOverField` specializes to `Spec k` for a field `k` and includes quasi-compactness.

## Sources

- Stacks Project, Groupoid Schemes, Section 39.4, Tag 022R, Definitions 39.4.1 and 39.4.5, and the two paragraphs following Definition 39.4.1, version of 14 July 2026, commit `4ac4815d5a00dc2eacab7824cf4e4baafe2773ac`. https://stacks.math.columbia.edu/tag/022R
