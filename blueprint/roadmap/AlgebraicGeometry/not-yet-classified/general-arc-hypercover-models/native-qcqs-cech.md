# Native qcqs cech

For a morphism `f : Y ⟶ X` of qcqs schemes, assuming `Over X` has finite products,
`native_qcqs_cech f` defines the Čech nerve as a simplicial object in `Over X`. At `[n]`, it is
the product in `Over X` of `n + 1` copies of `f`, whose domain is
`Y ×_X ⋯ ×_X Y`. A map `α : [m] → [n]` acts by the morphism whose `i`-th projection is the
`α(i)`-th projection. The comparison isomorphisms with these products are identities.

The construction is Mathlib's `cechNerveTerminalFrom` applied to `f` as an object of `Over X`.

## Sources

- Mathlib, `Mathlib/AlgebraicTopology/CechNerve.lean`, `cechNerveTerminalFrom`.
