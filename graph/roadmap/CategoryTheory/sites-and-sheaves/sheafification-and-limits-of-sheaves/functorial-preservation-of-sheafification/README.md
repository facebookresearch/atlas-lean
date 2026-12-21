# Functorial preservation of sheafification

Given a site and a functor between two coefficient categories, preservation of sheafification means that postcomposition takes every local equivalence of presheaves to a local equivalence in the new coefficients. A local equivalence induces bijections on maps into every sheaf.

## Idea

This criterion makes sense without choosing an associated sheaf for each presheaf. It tests which arrows should become invisible after sheafification.

## Statements

- [Functorial preservation of sheafification](statement.md) — `CategoryTheory.GrothendieckTopology.PreservesSheafification`.

## In Mathlib

- [The comparison between sheafifying and changing coefficients — `CategoryTheory.GrothendieckTopology.sheafifyCompIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/CompatibleSheafification.lean#L51 "CategoryTheory.GrothendieckTopology.sheafifyCompIso")
- [When the coefficient functor preserves matching limits and cover-indexed colimits, plus commutes with that functor up to isomorphism — `CategoryTheory.GrothendieckTopology.plusCompIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/CompatiblePlus.lean#L72 "CategoryTheory.GrothendieckTopology.plusCompIso")
