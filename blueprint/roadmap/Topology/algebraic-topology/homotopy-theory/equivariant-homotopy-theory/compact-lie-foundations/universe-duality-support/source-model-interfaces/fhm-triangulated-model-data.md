# Supplied triangulated data for the FHM comparison

The FHM triangulated input records preadditive categories C,D with zero objects, chosen integer shifts and additive shift functors, distinguished triangles satisfying the pretriangulated axioms and octahedron property, and the chosen shift-compatible exact functors/natural transformations used by F06/F07. The tensor-compatible version additionally records exact tensor factors and their required triangle/suspension compatibility. This is supplied source-model data; no native class or existence instance is asserted by it.

## Construction

Separate the distinguished-triangle data, the octahedron property and the shift-compatible triangle-preserving functor predicate. They are the distinct exact pinned Pretriangulated, IsTriangulated and Functor.IsTriangulated definitions already type-read. Their native credit/admission and the actual equivariant model instances remain H12/H04; a Quillen-exact additive functor is not substituted.

## Depends on

- [category](../../../../../../../CategoryTheory/categories-and-functors/category.md)
- [monoidal closed category](../../../../../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)

## Sources

- H. Fausk, P. Hu and J. P. May, Isomorphisms between left and right adjoints, TAC11(2003),107–131, revised21May2003 — [checked source](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf), §§7–8, compatible triangulations/exact functors.
- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, exact triangulated definition source — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/Pretriangulated.lean), Pretriangulated:66; separate Triangulated.lean:298 and Functor.lean:172 type/source evidence.

## Expansion

- Precise generic triangulated and exact-functor carriers for FHM: Represent chosen integer shifts and their additive shift functors; Represent the distinguished-triangle data of CategoryTheory.Pretriangulated; Represent the separate octahedron property CategoryTheory.IsTriangulated; Represent the shift-compatible triangle-preserving functor predicate CategoryTheory.Functor.IsTriangulated; Extract/check the actual new credit set and registry dependencies before any publication; current metadata reads are type evidence only.
- The genuine compact-Lie stable-model and triangulated realization: Actual compact-Lie stable model construction with the specified universe-dependent weak equivalences; Classical/orthogonal recognition and Quillen comparison under their true source hypotheses; Invertibility of indexed representation suspensions; Correct compact orbit detectors and their localizing generation; distinguish orthogonal point-set generators from homotopy-category generators; Exact tensor-compatible triangulated structure and justified coproduct preservation; Fix the standard indexed representation-sphere evaluation/coevaluation and actual suspension-compatibility maps used by the canonical b and double-V reduction.
