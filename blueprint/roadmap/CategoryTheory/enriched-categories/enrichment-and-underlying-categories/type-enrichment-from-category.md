# Type-enrichment of an ordinary category

Let $C$ be an ordinary category with morphism types in $\mathrm{Type}_v$. It has a $\mathrm{Type}_v$-enriched category structure on the same object type. The enriched Hom type is the ordinary morphism type, the enriched identity is the constant map from the singleton tensor unit to the ordinary identity, and enriched composition is the function $(f,g)\mapsto g\circ f$.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), CategoryTheory.enrichedCategoryTypeOfCategory, lines 170–177.
