# Testing exactness by a conservative family

Let $(F_i:C\to D_i)_{i\in I}$ be a family of functors between categories with zero morphisms. Assume each preserves zero morphisms and homology, and the family jointly reflects isomorphisms: if every $F_i$ sends a map to an isomorphism, it was already an isomorphism in $C$. If $C$ has a zero object and homology for short complexes, a short complex in $C$ is exact if and only if all its images under the $F_i$ are exact.

## Idea

Passing to homology turns this into a test for a zero object. Joint reflection is enough; no single functor needs to distinguish every isomorphism.

## Statements

- [Testing exactness by a conservative family — statement](statement.md) (`CategoryTheory.JointlyReflectIsomorphisms.exact_iff`)
