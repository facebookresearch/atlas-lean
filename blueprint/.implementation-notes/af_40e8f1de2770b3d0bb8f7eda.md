# Implementation notes

Reuse CategoryTheory.EnrichedCategory and CategoryTheory.EnrichedFunctor from pinned Mathlib/CategoryTheory/Enriched/Basic.lean, specializing the enrichment to cartesian simplicial sets. Their mapping-object, unit, composition and functor data are the native foundation; do not introduce a parallel structure.
