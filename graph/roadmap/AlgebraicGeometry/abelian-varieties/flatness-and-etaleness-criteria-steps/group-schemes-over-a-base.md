# Group schemes over a base

A scheme `G` over an arbitrary scheme `S`, with multiplication
`m : G ×ₛ G → G` over `S`, is a group scheme precisely when the induced multiplication makes
`G(T)` a group for every scheme `T` over `S`. Equivalently, `G` has a group-object structure in
`Over S` with multiplication `m`; bundled group schemes are `Grp (Over S)`.
A morphism over `S` is a group-scheme homomorphism precisely when it preserves multiplication:
identity preservation in `IsMonHom` follows from this condition for group objects.

## Expansion

Refinements of group schemes, defined on their own pages:

- [Smooth group schemes](is-smooth.md)
- [Flat group schemes](is-flat.md)
- [Separated group schemes](is-separated.md)
- [Group schemes of finite type over a field](is-finite-type-over-field.md)

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Groupoid Schemes, Section 39.4 (Tag 022R), Definition 39.4.1 and the two paragraphs after it (the
  identity and inverse morphisms $e$ and $i$, which make $G$ a group object over $S$, and a
  homomorphism as a morphism over $S$ compatible with the multiplications).
