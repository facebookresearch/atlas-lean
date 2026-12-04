# Equivalence of Type-enrichment and category data

For a fixed type $C$ of objects, the type of $\mathrm{Type}_v$-enriched category structures on $C$ is equivalent to the type of ordinary category structures on $C$ with morphism types in $\mathrm{Type}_v$:

$$
\operatorname{EnrichedCategory}(\mathrm{Type}_v,C)\simeq\operatorname{Category}_{v}(C).
$$

The forward map forms the ordinary category by evaluating the enriched identity and composition maps; the inverse map uses the ordinary Hom types, identities and composition as Type-enriched data.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), CategoryTheory.enrichedCategoryTypeEquivCategory, lines 179–186.
