# Simplicial category

Fix universes U contained in V. A U-small simplicial category C has a U-small set of
objects, a U-small simplicial set C(x,y) for each pair, composition maps C(y,z) × C(x,y)
→ C(x,z), and maps Δ[0] → C(x,x). Composition is associative and these maps are
two-sided units. A simplicial functor consists of an object map and maps of mapping
simplicial sets compatible with composition and units. Its homotopy category has
morphism sets π₀ C(x,y).

## Depends on

- [Simplicial set](../../../simplicial-set.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §1.1.4, description of simplicial categories and their homotopy categories.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), CategoryTheory.EnrichedCategory, lines 59–69, and CategoryTheory.EnrichedFunctor, lines 293 onward.
