# Testing exactness by a conservative family — statement

Let $(F_i:C\to D_i)_{i\in I}$ be a family of functors between categories with zero morphisms. Assume each preserves zero morphisms and homology, and the family jointly reflects isomorphisms: if every $F_i$ sends a map to an isomorphism, it was already an isomorphism in $C$. If $C$ has a zero object and homology for short complexes, a short complex in $C$ is exact if and only if all its images under the $F_i$ are exact.

Source: Mathlib, [`CategoryTheory.JointlyReflectIsomorphisms.exact_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/ReflectsIso/Exact.lean#L59 "CategoryTheory.JointlyReflectIsomorphisms.exact_iff").
