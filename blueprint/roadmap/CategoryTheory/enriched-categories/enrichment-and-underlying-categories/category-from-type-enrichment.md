# An ordinary category from Type-enrichment

Let $C$ be a type with an enrichment in the Cartesian monoidal category $\mathrm{Type}_v$. It determines an ordinary category on $C$ whose morphism type from $X$ to $Y$ is the enriched Hom type $C(X,Y)$. Its identity is the value of the enriched identity map on the singleton tensor unit; its composition sends $(f,g)$ to the value of the enriched composition map on $(f,g)$. The category laws follow from the enriched unit and associativity equations.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), CategoryTheory.categoryOfEnrichedCategoryType, lines 157–168.
